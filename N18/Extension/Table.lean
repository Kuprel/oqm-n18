import N18.Extension.Integer
import N18.Extension.Strip
import N18.IntervalProof

/-!
# Correctness of the integer tables

The test at an endpoint uses exactly the given longitudes and two
polygons. The extra term in its budget is the integral correction
proved in Compensated.
-/

namespace N18.Extension
open Finset Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

def G : ℕ := 14000

def layers (Y : ℕ → ℕ) (n a b c K S : ℕ) (t z : XY) : ℕ :=
  addUp (fun i => ipair D G a b c K S t.1 t.2 z.1 z.2 (Y i)) n

def value (Y : ℕ → ℕ) (n a b c K S : ℕ) (x : XY) (s : List XY) (t : XY) :=
  trap (layers Y n a b c K S t) x s

def checkEntry (Y : ℕ → ℕ) (n a b m c K S : ℕ) (x : XY) (s : List XY) (t : XY) :=
  decide (value Y n a b c K S x s t + 4*n*m^2*D^4 ≤
    4*n*(D-a)*(D-b)*D^4 + n*(a+11*b)*G*D^4)

def side (c K S : ℕ) : Edge := ⟨read D c,read D K,read D S⟩
def anchor (a b m : ℕ) : Anchor := ⟨read D a,read D b,read D m⟩

structure Band where
  lo : ℕ
  hi : ℕ
  k₀ : ℕ
  s₀ : ℕ
  k₁ : ℕ
  s₁ : ℕ
  fits : ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ d^2 + r^2 ≤ 1 ∧
    (side lo k₀ s₀).Fits d r ∧ (side hi k₁ s₁).Fits d r

def checkGrid (g : Angles) (z t : Polygon) (a b m c K S : ℕ) : Bool :=
  (t.x :: t.xs).all (checkEntry g.y g.n a b m c K S z.x z.xs)

variable {a b m c K S : ℕ} {Y : ℕ → ℕ} {n : ℕ}
variable {x : XY} {s : List XY}

theorem value_eq (ha : a ≤ D) (hb : a ≤ b) (c K S : ℕ)
    (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    (hx : chain (point D x) (s.map (point D))) (t : XY) :
    (value Y n a b c K S x s t : ℝ) = 2 * (D:ℝ)^6 *
     estimate (certified D Y n hn hY) (point D x) (s.map (point D))
        (read D a) (read D b) (read D c) (read D K) (read D S) (read D t.1) (read D t.2) := by
  apply trap_eq (by decide : 0 < D) _ _ _ hx
  intro z
  rw [layers,addUp_cast,row,mul_sum]
  have hg : read D G = δ := by norm_num [D,G,δ,Exact.read]
  exact sum_congr rfl fun i _ => pair_eq (by decide : 0 < D) (by decide : 2*G ≤ D)
    hg ha hb c K S _ _ _ _ (Y i)

theorem checkEntry_sound (hab : a ≤ b) (hb : b ≤ D)
    (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    (hx : chain (point D x) (s.map (point D))) {t : XY}
    (h : checkEntry Y n a b m c K S x s t = true) :
    estimate (certified D Y n hn hY) (point D x) (s.map (point D))
        (read D a) (read D b) (read D c) (read D K) (read D S) (read D t.1) (read D t.2)
          ≤ 2*n*((1-read D a)*(1-read D b)-read D m^2+adjustment (read D a) (read D b)) := by
  have hD : 0 < D := by decide
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have ha := hab.trans hb
  unfold checkEntry at h
  have he := of_decide_eq_true h
  have h' : (value Y n a b c K S x s t:ℝ) + 4*n*(m:ℝ)^2*(D:ℝ)^4 ≤
      4*(n:ℝ)*↑(D-a:ℕ)*↑(D-b:ℕ)*(D:ℝ)^4 + n*((a:ℝ)+11*b)*G*(D:ℝ)^4 := by exact_mod_cast he
  have hg : (G:ℝ) = D*δ := by norm_num [G,D,δ]
  rw [value_eq ha hab c K S hn hY hx,Nat.cast_sub ha,Nat.cast_sub hb,← read_mul hD m,
    ← read_mul hD a,← read_mul hD b,hg] at h'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(D:ℝ)^6 by positivity)
  unfold adjustment
  linarith only [h']

theorem table_sound (hab : a ≤ b) (hb : b ≤ D)
    (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    (hx : cover (point D x) (s.map (point D))) {p : XY} {w : List XY}
    (hp : cover (point D p) (w.map (point D)))
    (h : (p::w).all (checkEntry Y n a b m c K S x s) = true) :
    (side c K S).Pass (certified D Y n hn hY) (point D x) (s.map (point D)) (anchor a b m) := by
  have hat : read D a ≤ read D b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  refine pass_of_vertices hx hp hat (read_nneg _ _) ?_
  intro t ht
  rw [← List.map_cons] at ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact checkEntry_sound hab hb hn hY hx.2 (List.all_eq_true.mp h y hy)

theorem validate (s : Band) (g : Angles) (z t : Polygon)
    {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : read D s.lo ≤ bias p) (hu : bias p ≤ read D s.hi)
    {a b m : ℕ} (hab : a ≤ b) (hb : b ≤ D)
    (h₀ : checkGrid g z t a b m s.lo s.k₀ s.s₀ = true)
    (h₁ : checkGrid g z t a b m s.hi s.k₁ s.s₁ = true) :
    (anchor a b m).Valid p := by
  obtain ⟨d,r,hd,hr,hdr,he,hf⟩ := s.fits
  have ha : (anchor a b m).a ≤ (anchor a b m).b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  exact grid_valid z.spans (read_nneg _ _) ha hd hr hdr he hf
    (table_sound hab hb g.pos g.bound z.spans t.spans h₀)
    (table_sound hab hb g.pos g.bound z.spans t.spans h₁)
    hp hq hl hu

#print axioms validate
end
end N18.Extension
