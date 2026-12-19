import N18.ExactCost

/-!
# Integer tests for a polygonal cover of the disk
-/

namespace N18.Quadrature.Exact
noncomputable section

abbrev XY := ℕ × ℕ

def point (D : ℕ) (x : XY) : Pt := ⟨read D x.1, read D x.2⟩

def link (D : ℕ) (x y : XY) : Bool :=
  decide (x.1 < y.1) &&
    decide ((dist y.1 x.1 ^ 2 + dist y.2 x.2 ^ 2)*D^2 ≤ dist (y.1*x.2) (x.1*y.2) ^ 2)

def check (D : ℕ) (x : XY) : List XY → Bool
  | [] => x.1 == D
  | y :: s => link D x y && check D y s

variable {D : ℕ}

theorem link_sound (hD : 0 < D) {x y : XY} (h : link D x y = true) :
    (point D x).Link (point D y) := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨(div_lt_div_iff_of_pos_right hd).mpr (by exact_mod_cast h.1),
    read_nneg _ _,read_nneg _ _,?_⟩
  have hl : ((dist y.1 x.1 : ℝ)^2+(dist y.2 x.2 : ℝ)^2)*(D:ℝ)^2 ≤
      (dist (y.1*x.2) (x.1*y.2) : ℝ)^2 := by exact_mod_cast h.2
  simp only [cast_dist,sq_abs,Nat.cast_mul] at hl
  simp only [point,read]
  field_simp
  linarith only [hl]

theorem check_sound (hD : 0 < D) {x : XY} {s : List XY} (h : check D x s = true) :
    chain (point D x) (s.map (point D)) := by
  induction s generalizing x with
  | nil =>
    have hd : (0:ℝ) < D := by exact_mod_cast hD
    have hz : x.1 = D := by simpa [check] using h
    exact ⟨by simp [point,read,hz,hd.ne'],read_nneg _ _⟩
  | cons y s ih =>
    rw [check,Bool.and_eq_true] at h
    exact ⟨link_sound hD h.1,ih h.2⟩

theorem cover_sound (hD : 0 < D) {x : XY} {s : List XY} (h0 : x.1 = 0)
    (h : check D x s = true) :
    cover (point D x) (s.map (point D)) :=
  ⟨by simp [point,read,h0],check_sound hD h⟩

#print axioms cover_sound
end
end N18.Quadrature.Exact
