import N18.Table
import N18.NodesCheck

/-!
# Checking a strip of bias values

A strip has two endpoints. At each one we bound the integral by a sum
over a polygon in latitude, a polygon in Alice's direction and a finite
set of longitudes. The two endpoint bounds imply the continuous result
by convexity and the supporting lines in `grid_valid`.
-/

namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

/-- Common denominator for the polygons, nodes and knots. -/
def D : ℕ := 1000000

structure Angles where
  n : ℕ
  y : ℕ → ℕ
  pos : 0 < n
  bound : ∀ i < n, node n i ≤ read D (y i)

structure Polygon where
  x : XY
  xs : List XY
  spans : cover (point D x) (xs.map (point D))

structure Strip where
  lo : ℕ
  hi : ℕ
  k₀ : ℕ
  s₀ : ℕ
  k₁ : ℕ
  s₁ : ℕ
  fits : ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ d^2 + r^2 ≤ 1 ∧
    (edge D lo k₀ s₀).Fits d r ∧ (edge D hi k₁ s₁).Fits d r

def test (g : Angles) (z t : Polygon) (a b m c K S : ℕ) : Bool :=
  (t.x :: t.xs).all (entry D g.y g.n a b m c K S z.x z.xs)

theorem validate (s : Strip) (g : Angles) (z t : Polygon)
    {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : read D s.lo ≤ bias p) (hu : bias p ≤ read D s.hi)
    {a b m : ℕ} (hab : a ≤ b) (hb : b ≤ D)
    (h₀ : test g z t a b m s.lo s.k₀ s.s₀ = true)
    (h₁ : test g z t a b m s.hi s.k₁ s.s₁ = true) :
    (knot D a b m).Valid p := by
  obtain ⟨d,r,hd,hr,hdr,he,hf⟩ := s.fits
  have ha : (knot D a b m).a ≤ (knot D a b m).b :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  exact grid_valid z.spans ha hd hr hdr he hf
    (table_sound (by decide : 0 < D) hab hb g.pos g.bound z.spans t.spans h₀)
    (table_sound (by decide : 0 < D) hab hb g.pos g.bound z.spans t.spans h₁)
    hp hq hl hu

/-- Split large Boolean computations so kernel reduction stays local to a few rows. -/
theorem rows {f : XY → Bool} {xs : List XY} (n : ℕ)
    (hx : (xs.take n).all f = true) (hy : (xs.drop n).all f = true) :
    xs.all f = true := by
  have h : (xs.take n ++ xs.drop n).all f = true := by
    simp only [List.all_append,hx,hy,Bool.and_true]
  rwa [List.take_append_drop] at h

end
end N18.Quadrature.Exact.Certificate
