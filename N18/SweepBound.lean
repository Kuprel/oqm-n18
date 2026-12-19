import N18.ChargePair

namespace N18.Quadrature
open Finset
noncomputable section

structure Grid where
  n : ℕ
  Y : ℕ → ℝ
  pos : 0 < n
  upper : ∀ i < n, node n i ≤ Y i

theorem Grid.nonneg (g : Grid) {i : ℕ} (hi : i ∈ range g.n) : 0 ≤ g.Y i :=
  (node_nonneg g.pos i (mem_range.mp hi)).trans (g.upper i (mem_range.mp hi))

def row (g : Grid) (a b c K S t h z y : ℝ) :=
  ∑ i ∈ range g.n, both a b 1 (c*z) (K*z) (t*z) (S*h*g.Y i*y)

variable {a b S : ℝ}

theorem row_under (g : Grid) (hab : a ≤ b) (c K t : ℝ)
    (hs : 0 ≤ S) {h : ℝ} (hh : 0 ≤ h) :
    Under (row g a b c K S t h) :=
  Under.sum _ (fun i z y => both a b 1 (c*z) (K*z) (t*z) (S*h*g.Y i*y))
    (fun _i hi => both_latitude hab _ _ _ _ (mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)))

theorem row_direction (g : Grid) (hab : a ≤ b) (c K z : ℝ) (hs : 0 ≤ S)
    {y : ℝ} (hy : 0 ≤ y) :
    Under (fun t h => row g a b c K S t h z y) := by
  have he (h i) : S*h*g.Y i*y = h*(S*g.Y i*y) := by ring
  simp only [row,he]
  exact Under.sum _ (fun i t h => both a b 1 (c*z) (K*z) (t*z) (h*(S*g.Y i*y)))
    (fun i hi => both_direction hab _ _ _ _ (mul_nonneg (mul_nonneg hs (g.nonneg hi)) hy))

end
end N18.Quadrature

namespace N18.Radial
open Quadrature Finset Real
noncomputable section
variable {a b h p : ℝ}

theorem paid_turn (p a b : ℝ) (u : Direction) (x : E) (h y t d : ℝ)
    (hy : flatten u (turn d x) = lengthMass x * h * y * cos (t+d)) :
    paid p u a b (turn d x) = lengthMass x *
      both a b 1 (bias p * |height x|) ((bias p + 1 / bias p) * |height x|)
        (|u.z| * |height x|) (scale p*h*y*cos (t+d)) := by
  have hl : lengthMass (turn d x) = lengthMass x := by
    simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]
  rw [paid_eq,turn_pole,abs_neg,hy,hl,pole_eq,abs_mul,abs_of_nonneg (length_nonneg x),
    ← both_scale (length_nonneg x)]
  congr 1 <;> ring

theorem sweep_upper (g : Grid) (p : ℝ) (u : Direction) (hab : a ≤ b)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) (x : E) :
    ∃ y, |height x|^2 + y^2 ≤ 1 ∧ 0 ≤ y ∧
      sweep p u a b g.n x ≤ lengthMass x *
        (2*row g a b (bias p) (bias p+1/bias p) (scale p) |u.z| h |height x| y) := by
  obtain ⟨y,t,hY,hy,ht⟩ := around_pole u x hh hu
  refine ⟨y,hY,hy,?_⟩
  let D := bias p * |height x|
  let Q := (bias p + 1 / bias p) * |height x|
  let X := |u.z| * |height x|
  let k := scale p*h*y
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (scale_nonneg _) hh) hy
  have he (v) : both a b 1 D Q X (k*(-v)) = both a b 1 D Q X (k*v) := by
    rw [mul_neg,both_even_right]
  unfold sweep
  simp_rw [fun d => paid_turn p a b u x h y t d (ht d),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg x)
  refine (orbit_bound (both_along hab 1 D Q X k) he g.pos t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold row
  refine sum_le_sum fun i hi => ?_
  exact both_mono hab _ _ _ _ (mul_nonneg hk (node_nonneg g.pos _ (mem_range.mp hi)))
    ((mul_le_mul_of_nonneg_left (g.upper i (mem_range.mp hi)) hk).trans_eq (by unfold k; ring))

#print axioms sweep_upper
end
end N18.Radial
