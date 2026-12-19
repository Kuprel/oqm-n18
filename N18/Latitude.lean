import N18.Rotation

/-!
# The absolute height of a random direction

A rotation in each of two coordinate planes preserves the integral.
Differentiating the two identities gives the mean absolute height without
a spherical-coordinate change of variables.
-/
namespace N18.Radial
open MeasureTheory Filter
open scoped Topology
noncomputable section

def ratio (r z : ℝ) := z / (r + |z|)

theorem ratio_bound {r : ℝ} (hr : 0 ≤ r) (z : ℝ) : |ratio r z| ≤ 1 := by
  rw [ratio,abs_div,abs_of_nonneg (add_nonneg hr (abs_nonneg z))]
  by_cases h : r + |z| = 0
  · simp [h]
  · rw [div_le_iff₀ (lt_of_le_of_ne (add_nonneg hr (abs_nonneg _)) (Ne.symm h))]
    linarith

theorem ratio_lip {r : ℝ} (hr : 0 < r) (z w : ℝ) :
    r * |ratio r z - ratio r w| ≤ 2 * |z-w| := by
  have hw : 0 < r + |w| := by positivity
  have hz : 0 < r + |z| := by positivity
  have he : (r + |z|) * (ratio r z - ratio r w) = z - w + ratio r w * (|w|-|z|) := by
    unfold ratio
    field_simp
    ring
  have hb : |(|w| - |z|)| ≤ |z-w| := by
    rw [abs_le]
    constructor
    · linarith [abs_sub_abs_le_abs_sub z w]
    · simpa [abs_sub_comm w z] using abs_sub_abs_le_abs_sub w z
  calc
    _ ≤ (r + |z|) * |ratio r z - ratio r w| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
    _ = |z - w + ratio r w * (|w| - |z|)| := by
      rw [← he,abs_mul,abs_of_pos hz]
    _ ≤ |z-w| + |ratio r w * (|w| - |z|)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,two_mul]
      exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) (ratio_bound hr.le w)).trans hb)

theorem ratio_deriv {r z y : ℝ} (hr : 0 < r) (hz : z ≠ 0) :
    HasDerivAt (fun t => ratio r (coord z y t)) (y * r / (r + |z|)^2) 0 := by
  have h := coord_deriv z y
  rcases lt_or_gt_of_ne hz with h1|h1
  · have hn : r - coord z y 0 ≠ 0 := by rw [coord_zero]; linarith
    have he := h.div ((hasDerivAt_const (0:ℝ) r).sub h) hn
    have heq : (y * (r - coord z y 0) - coord z y 0 * (0 - y))/(r - coord z y 0)^2 =
        y * r / (r + |z|)^2 := by rw [coord_zero,abs_of_neg h1]; ring
    rw [← heq]
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds
      (show coord z y 0 < 0 by simpa))] with t ht
    change coord z y t < 0 at ht
    simp only [Pi.div_apply,Pi.add_apply,Pi.neg_apply,ratio,abs_of_neg ht,sub_eq_add_neg]
  · have hn : r + coord z y 0 ≠ 0 := by rw [coord_zero]; linarith
    have he := h.div ((hasDerivAt_const (0:ℝ) r).add h) hn
    have heq : (y * (r + coord z y 0) - coord z y 0 * (0 + y))/(r + coord z y 0)^2 =
        y * r / (r + |z|)^2 := by rw [coord_zero,abs_of_pos h1]; ring
    rw [← heq]
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds
      (show 0 < coord z y 0 by simpa))] with t ht
    change 0 < coord z y t at ht
    simp only [Pi.div_apply,Pi.add_apply,ratio,abs_of_pos ht]

def mixed (u : Direction) (t : ℝ) (x : E) :=
  radial x * (coord (lin u x) (-lin pole x) t *
    ratio ‖x‖ (coord (lin pole x) (lin u x) t))

def delta (u : Direction) (x : E) :=
  radial x * ((-lin pole x) * ratio ‖x‖ (lin pole x) +
    lin u x * (lin u x * ‖x‖ / (‖x‖ + |lin pole x|)^2))

theorem mixed_deriv (u : Direction) (x : E) (h : lin pole x ≠ 0) :
    HasDerivAt (fun t => mixed u t x) (delta u x) 0 := by
  have hr := lt_of_lt_of_le (abs_pos.mpr h) (lin_bound pole x)
  simpa only [coord_zero,delta] using! (((coord_deriv (lin u x) (-lin pole x)).mul
    (ratio_deriv (y := lin u x) hr h)).const_mul (radial x))

def lengthMass (x : E) := radial x * ‖x‖

theorem lengthMass_int : Integrable lengthMass := by
  refine Continuous.integrable_of_hasCompactSupport ?_
    (compact_radial.mul_right (f' := fun x => ‖x‖))
  unfold lengthMass radial
  fun_prop

theorem mixed_lip (u : Direction) (x : E) (t : ℝ) :
    |mixed u t x - mixed u 0 x| ≤ 6 * |t| * lengthMass x := by
  by_cases h : x = 0
  · simp [h,mixed,coord,lin,ratio,lengthMass]
  have hr := norm_pos_iff.mpr h
  let z := lin pole x
  let y := lin u x
  let Z := coord z y t
  let Y := coord y (-z) t
  have hz : |z| ≤ ‖x‖ := lin_bound _ _
  have hy : |y| ≤ ‖x‖ := lin_bound _ _
  have hZ : |Z-z| ≤ 2 * |t| * ‖x‖ := coord_dist hz hy t
  have hY : |Y-y| ≤ 2 * |t| * ‖x‖ := coord_dist hy (by simpa using hz) t
  have ha : |(Y-y) * ratio ‖x‖ Z| ≤ 2 * |t| * ‖x‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ratio_bound hr.le _)).trans hY
  have hb : |y * (ratio ‖x‖ Z - ratio ‖x‖ z)| ≤ 4 * |t| * ‖x‖ := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hy (abs_nonneg _)) ?_
    linarith only [ratio_lip hr Z z,hZ]
  simp only [mixed,coord_zero,← mul_sub,abs_mul,abs_of_nonneg (radial_nonneg _),lengthMass]
  change radial x * |Y * ratio ‖x‖ Z - y * ratio ‖x‖ z| ≤ _
  rw [show Y * ratio ‖x‖ Z - y * ratio ‖x‖ z =
      (Y-y) * ratio ‖x‖ Z + y * (ratio ‖x‖ Z - ratio ‖x‖ z) by ring]
  rw [mul_left_comm (6 * |t|)]
  apply mul_le_mul_of_nonneg_left _ (radial_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [ha,hb])

#print axioms mixed_deriv
#print axioms mixed_lip
end
end N18.Radial
