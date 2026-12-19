import N18.ExactSum
import N18.GridValid

namespace N18.Quadrature.Exact
open Radial
noncomputable section

def entry (D : ℕ) (Y : ℕ → ℕ) (n a b m c K S : ℕ) (x : XY) (s : List XY) (t : XY) :=
  decide (value D Y n a b c K S x s t + 4*n*m^2*D^4 ≤ 4*n*(D-a)*(D-b)*D^4)

def edge (D c K S : ℕ) : Edge := ⟨read D c,read D K,read D S⟩
def knot (D a b m : ℕ) : Knot := ⟨read D a,read D b,read D m⟩

variable {D a b m c K S : ℕ} {Y : ℕ → ℕ} {n : ℕ}
variable {x : XY} {s : List XY}

theorem entry_sound (hD : 0 < D) (hab : a ≤ b) (hb : b ≤ D)
    (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    (hx : chain (point D x) (s.map (point D))) {t : XY}
    (h : entry D Y n a b m c K S x s t = true) :
    estimate (certified D Y n hn hY) (point D x) (s.map (point D))
        (read D a) (read D b) (read D c) (read D K) (read D S) (read D t.1) (read D t.2)
          ≤ 2*n*((1-read D a)*(1-read D b)-read D m^2) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have ha := hab.trans hb
  unfold entry at h
  have he := of_decide_eq_true h
  have h' : (value D Y n a b c K S x s t:ℝ) + 4*n*(m:ℝ)^2*(D:ℝ)^4 ≤
      4*(n:ℝ)*↑(D-a:ℕ)*↑(D-b:ℕ)*(D:ℝ)^4 := by exact_mod_cast he
  rw [value_eq hD ha hab c K S hn hY hx,Nat.cast_sub ha,Nat.cast_sub hb,← read_mul hD m,
    ← read_mul hD a,← read_mul hD b] at h'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(D:ℝ)^6 by positivity)
  linarith only [h']

theorem table_sound (hD : 0 < D) (hab : a ≤ b) (hb : b ≤ D)
    (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    (hx : cover (point D x) (s.map (point D))) {p : XY} {w : List XY}
    (hp : cover (point D p) (w.map (point D)))
    (h : (p::w).all (entry D Y n a b m c K S x s) = true) :
    (edge D c K S).Pass (certified D Y n hn hY) (point D x) (s.map (point D)) (knot D a b m) := by
  have hat : read D a ≤ read D b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  refine pass_of_vertices hx hp hat (read_nneg _ _) ?_
  intro t ht
  rw [← List.map_cons] at ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact entry_sound hD hab hb hn hY hx.2 (List.all_eq_true.mp h y hy)

#print axioms table_sound
end
end N18.Quadrature.Exact
