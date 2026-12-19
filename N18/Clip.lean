import N18.CapIntegral
import N18.ArcBound

/-!
# Clipping the two signed projections

The loss from having two directions at a nonzero angle is controlled by
the measure of their disagreement wedge. We estimate it before splitting
a direction according to the sign of its polar coordinate.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section

def clamp (r z : ℝ) := max (-r) (min r z)

theorem clamp_mono (r : ℝ) : Monotone (clamp r) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_pos {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) : clamp r z = min r z :=
  max_eq_right (le_trans (neg_nonpos.mpr hr) (le_min hr hz))

theorem clamp_neg {r z : ℝ} (hr : 0 ≤ r) (hz : z ≤ 0) : clamp r z = -min r (-z) := by
  rw [clamp,min_eq_right (hz.trans hr)]
  rcases le_total (-r) z with h|h
  · rw [max_eq_right h,min_eq_right (by linarith : -z ≤ r),neg_neg]
  · rw [max_eq_left h,min_eq_left (by linarith : r ≤ -z)]

theorem clamp_abs {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    |clamp r z| = |z| - max (z-r) 0 - max (-z-r) 0 := by
  rcases le_total 0 z with h|h
  · rw [clamp_pos hr h,abs_of_nonneg (le_min hr h),abs_of_nonneg h,
      max_eq_right (by linarith : -z-r ≤ 0)]
    rcases le_total z r with hz|hz
    · rw [min_eq_right hz,max_eq_right (by linarith : z-r ≤ 0)]; ring
    · rw [min_eq_left hz,max_eq_left (by linarith : 0 ≤ z-r)]; ring
  · rw [clamp_neg hr h,abs_neg,abs_of_nonneg (le_min hr (neg_nonneg.mpr h)),
      abs_of_nonpos h,max_eq_right (by linarith : z-r ≤ 0)]
    rcases le_total (-z) r with hz|hz
    · rw [min_eq_right hz,max_eq_right (by linarith : -z-r ≤ 0)]; ring
    · rw [min_eq_left hz,max_eq_left (by linarith : 0 ≤ -z-r)]; ring

def clipped (v : Direction) (b : ℝ) (x : E) :=
  clamp (b * lengthMass x) (charge v x)

theorem clipped_int (v : Direction) (b : ℝ) : Integrable (clipped v b) :=
  (lengthMass_int.const_mul b).neg.sup ((lengthMass_int.const_mul b).inf (int_charge v))

theorem neg_lin (v : Direction) (x : E) : lin v.neg x = -lin v x := by
  simp [Direction.neg,lin,vec,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem clipped_total (v : Direction) {b : ℝ} (h : 0 ≤ b) (h' : b < 1) :
    ∫ x, |clipped v b x| = (2*b-b^2) * total pole := by
  have he (x : E) : |clipped v b x| = |charge v x| - cap v b x - cap v.neg b x := by
    have hx : 0 ≤ lengthMass x := mul_nonneg (radial_nonneg _) (norm_nonneg _)
    have hv : charge v.neg x = -charge v x := by rw [charge,neg_lin,mul_neg,charge]
    rw [clipped,clamp_abs (mul_nonneg h hx),cap,cap,hv]
  simp_rw [he]
  have hi : Integrable (fun x => |charge v x| - cap v b x) := (int_charge v).abs.sub (cap_int v b)
  rw [integral_sub hi (cap_int v.neg b),
    integral_sub (int_charge v).abs (cap_int v b),cap_total v h h',cap_total v.neg h h']
  change total v - _ - _ = _
  rw [total_eq v pole]
  ring

def excess (v : Direction) (b : ℝ) (x : E) :=
  b * lengthMass x * polarity (lin v x) - clipped v b x

theorem pol_abs (z : ℝ) : |polarity z| = 1 := by unfold polarity; split <;> norm_num

theorem int_pol {f g : E → ℝ} (hf : Integrable f) (hg : Measurable g) :
    Integrable (fun x => f x * polarity (g x)) := by
  refine hf.abs.mono' (hf.aestronglyMeasurable.mul
    (polarity_meas.comp hg).aestronglyMeasurable) ?_
  exact ae_of_all _ (fun x => by simp only [Real.norm_eq_abs,abs_mul,pol_abs,mul_one]; exact le_rfl)

theorem excess_int (v : Direction) (b : ℝ) : Integrable (excess v b) :=
  (int_pol (lengthMass_int.const_mul _) (continuous_lin v).measurable).sub (clipped_int v b)

theorem excess_sign (v : Direction) {b : ℝ} (h : 0 ≤ b) (x : E) :
    (0 ≤ lin v x → 0 ≤ excess v b x) ∧ (lin v x < 0 → excess v b x ≤ 0) := by
  · have hr := mul_nonneg h (show 0 ≤ lengthMass x from
      mul_nonneg (radial_nonneg _) (norm_nonneg _))
    constructor
    · intro hx
      have hp : 0 ≤ charge v x := mul_nonneg (radial_nonneg _) hx
      simp only [excess,clipped,clamp_pos hr hp,polarity,if_pos hx,mul_one]
      exact sub_nonneg.mpr (min_le_left _ _)
    · intro hx
      simp only [excess,clipped,clamp,polarity,if_neg hx.not_ge,mul_neg_one]
      exact sub_nonpos.mpr (le_max_left _ _)

#print axioms clipped_total
end
end N18.Radial
