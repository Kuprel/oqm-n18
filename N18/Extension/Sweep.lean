import N18.Extension.Mixture
import N18.AngularArea

/-!
# Quadrature for the corrected cost

The sum over a complete orbit is bounded using the angular polygon.
The latitude bound is then the area of a polygonal line. The result
holds for every direction, including the pole.
-/

namespace N18.Extension
open Radial Quadrature MeasureTheory Finset
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def paid (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  adjusted p u a b x + adjusted p u a b (flipPole x)

def sweep (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) (x : E) :=
  ∑ i ∈ range (n+n), paid p u a b (turn (i*(2*step n)) x)

theorem paid_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (paid p u a b) :=
  (adjusted_int p u a b).add (flipPole.measurePreserving.integrable_comp_of_integrable (adjusted_int _ _ _ _))

theorem sweep_int (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) :
    Integrable (sweep p u a b n) :=
  integrable_finsetSum _ (fun i _ => (turn ((i:ℝ)*(2*step n))).measurePreserving.integrable_comp_of_integrable
    (paid_int p u a b))

theorem sweep_mean (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) :
    ∫ x, sweep p u a b n x = 4 * n * ∫ x, adjusted p u a b x := by
  have hi (t) : Integrable (fun x => paid p u a b (turn t x)) :=
    (turn t).measurePreserving.integrable_comp_of_integrable (paid_int _ _ _ _)
  have hi' : Integrable (fun x => adjusted p u a b (flipPole x)) :=
    flipPole.measurePreserving.integrable_comp_of_integrable (adjusted_int _ _ _ _)
  unfold sweep
  rw [integral_finsetSum _ (fun i _ => hi _)]
  simp only [change_var _ (paid p u a b),sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
  unfold paid
  rw [integral_add (adjusted_int p u a b) hi',change_var]
  ring


theorem paid_eq (p : ℝ) (u : Direction) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    paid p u a b x = both a b (baseFn x) (bias p * |charge pole x|)
      (slope (bias p)*|charge pole x|) (signedTip (lengthMass x) |charge pole x|)
      (|u.z| * |charge pole x|) (scale p * flatten u x) := by
  have hl : lengthMass (flipPole x) = lengthMass x := by
    simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]
  have hq (v : Direction) : charge v (flipPole x) =
      2*charge pole x*dot v pole-charge v x := by
    unfold flipPole
    simp only [charge,reflect_lin,radial,LinearIsometryEquiv.norm_map]
    ring
  have hz : charge pole (flipPole x) = charge pole x := by
    rw [hq,show dot pole pole = 1 by norm_num [dot,pole]]
    ring
  have ht : flatten u (flipPole x) = -flatten u x := by
    simp [flatten,hq,dot,first,second,pole]
    ring

  have he (y) : amp p u y = scale p * flatten u y + u.z * charge pole y := rfl
  rw [paid,fee_at p u ha hb,fee_at p u ha hb]
  simp only [baseFn,hl,he,hz,ht]
  rw [add_comm (scale p * flatten u x),mul_neg,add_comm (-(scale p * flatten u x)),
    ← sub_eq_add_neg,← abs_mul]
  change both a b (baseFn x) (bias p * |charge pole x|) (slope (bias p)*|charge pole x|)
    (signedTip (lengthMass x) |charge pole x|) (u.z*charge pole x) (scale p * flatten u x) = _
  rw [baseFn]
  rcases le_total 0 (u.z*charge pole x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,both_even_left]

variable {a b h : ℝ}

def row (g : Grid) (a b c K S t h z y : ℝ) :=
  ∑ i ∈ range g.n, pairAt a b z (c*z) (K*z) (t*z) (S*h*g.Y i*y)

theorem row_under (g : Grid) (hab : a ≤ b) (c K t : ℝ)
    {S : ℝ} (hs : 0 ≤ S) (hh : 0 ≤ h) :
    Under (row g a b c K S t h) :=
  Under.sum _ (fun i z y => pairAt a b z (c*z) (K*z) (t*z) (S*h*g.Y i*y))
    (fun _i hi => pair_latitude hab _ _ _ _ (mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)))

theorem row_direction (g : Grid) (hab : a ≤ b) (c K z : ℝ) {S : ℝ} (hs : 0 ≤ S)
    {y : ℝ} (hy : 0 ≤ y) :
    Under (fun t h => row g a b c K S t h z y) := by
  have he (h i) : S*h*g.Y i*y = h*(S*g.Y i*y) := by ring
  simp only [row,he]
  exact Under.sum _ (fun i t h => pairAt a b z (c*z) (K*z) (t*z) (h*(S*g.Y i*y)))
    (fun i hi => pair_direction hab _ _ _ _ (mul_nonneg (mul_nonneg hs (g.nonneg hi)) hy))

theorem paid_turn (p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : Direction) (x : E) (h y t d : ℝ)
    (hy : flatten u (turn d x) = lengthMass x * h * y * Real.cos (t+d)) :
    paid p u a b (turn d x) = lengthMass x *
      pairAt a b |height x| (bias p * |height x|) (slope (bias p) * |height x|)
        (|u.z| * |height x|) (scale p*h*y*Real.cos (t+d)) := by
  have hl : lengthMass (turn d x) = lengthMass x := by
    simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]
  rw [paid_eq p u ha hb,baseFn,turn_pole,abs_neg,hy,hl,pole_eq,abs_mul,
    abs_of_nonneg (length_nonneg x),pairAt,← both_scale (length_nonneg x)]
  unfold base signedTip
  congr 1 <;> ring

theorem sweep_upper (g : Grid) (p : ℝ) (u : Direction) (ha : 0 ≤ a) (hab : a ≤ b)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) (x : E) :
    ∃ y, |height x|^2 + y^2 ≤ 1 ∧ 0 ≤ y ∧
      sweep p u a b g.n x ≤ lengthMass x *
        (2*row g a b (bias p) (slope (bias p)) (scale p) |u.z| h |height x| y) := by
  obtain ⟨y,t,hY,hy,ht⟩ := around_pole u x hh hu
  refine ⟨y,hY,hy,?_⟩
  let z := |height x|
  let H := bias p * z
  let Q := slope (bias p) * z
  let X := |u.z| * z
  let k := scale p*h*y
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (scale_nonneg _) hh) hy
  have he (v) : pairAt a b z H Q X (k*(-v)) = pairAt a b z H Q X (k*v) := by
    rw [mul_neg,pairAt,pairAt,both_even_right]
  unfold sweep
  simp_rw [fun d => paid_turn p ha (ha.trans hab) u x h y t d (ht d),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg x)
  refine (orbit_bound (both_along hab (base 1 z) H Q (signedTip 1 z) X k) he g.pos t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold row
  refine sum_le_sum fun i hi => ?_
  exact both_mono hab _ _ _ _ _ (mul_nonneg hk (node_nonneg g.pos _ (mem_range.mp hi)))
    ((mul_le_mul_of_nonneg_left (g.upper i (mem_range.mp hi)) hk).trans_eq (by unfold k; ring))

def estimate (g : Grid) (q : Pt) (s : List Pt) (a b c K S t h : ℝ) :=
  area (row g a b c K S t h) q s

theorem under_estimate (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    {a b S : ℝ} (hab : a ≤ b) (c K : ℝ) (hS : 0 ≤ S) :
    Under (estimate g q s a b c K S) := by
  intro x y x' y' u v t hx hx' hy hy' hu hv he ht ht'
  exact area_mix hq fun z r _ hr => row_direction g hab c K z hS hr
    x y x' y' u v t hx hx' hy hy' hu hv he ht ht'

theorem mean_upper (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    (p : ℝ) (u : Direction) {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) :
    2*g.n * (meanCost p u a b + adjustment a b) ≤
      estimate g q s a b (bias p) (slope (bias p)) (scale p) |u.z| h := by
  let F := row g a b (bias p) (slope (bias p)) (scale p) |u.z| h
  have hf : Under F := row_under g hab _ _ _ (scale_nonneg p) hh
  have he : Under (fun z y => 2*F z y) := by simpa only [two_mul] using hf.add hf
  have hl := latitude_upper _ he hq _ (sweep_int p u a b g.n) (sweep_upper g p u ha hab hh hu)
  have hA : area (fun z y => 2*F z y) q s = 2 * area F q s := by
    simpa using area_line F F 2 0 q s
  rw [sweep_mean,hA,adjusted_total] at hl
  apply le_of_mul_le_mul_left _ (total_pos pole)
  change total pole * _ ≤ total pole * area F q s
  linarith only [hl]

end
end N18.Extension
