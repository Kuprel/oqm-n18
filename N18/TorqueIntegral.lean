import N18.Torque

namespace N18.Radial
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem torque_int (v u : Direction) (hu : dot u v = 0) (t : ℝ) :
    Integrable (torque v u t) := by
  obtain ⟨L,hL⟩ := torque_transport v u hu t
  rw [hL]
  apply L.measurePreserving.integrable_comp_of_integrable
  apply (int_charge v).abs.mono'
  · apply Measurable.aestronglyMeasurable
    unfold torque coord lin radial
    fun_prop
  refine ae_of_all _ fun x => ?_
  simp only [torque,coord_zero,Real.norm_eq_abs,abs_mul,abs_div,abs_abs,abs_pow,
    abs_norm,charge]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases h : x = 0
  · simp [h,lin]
  rw [div_le_iff₀ (by have := norm_pos_iff.mpr h; positivity),mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (lin_bound v x) (lin_bound u x) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)

theorem triple_shift {z y Z Y r : ℝ} (t : ℝ) (hz : |z| ≤ r) (hy : |y| ≤ r)
    (hZ : |Z| ≤ r) (_hY : |Y| ≤ r) (az : |Z-z| ≤ 2 * |t| * r)
    (ay : |Y-y| ≤ 2 * |t| * r) :
    |Z * |Z| * Y - z * |z| * y| ≤ (6 * |t| * r) * r ^ 2 := by
  have hr := (abs_nonneg z).trans hz
  have hh : |(|Z| - |z|)| ≤ 2 * |t| * r := by
    rw [abs_le]
    have he := abs_sub_abs_le_abs_sub z Z
    rw [abs_sub_comm z Z] at he
    constructor <;> linarith only [az,he,abs_sub_abs_le_abs_sub Z z]
  have h1 : |Z * |Z| * (Y-y)| ≤ r * r * (2 * |t| * r) := by
    rw [abs_mul,abs_mul,abs_abs]
    exact mul_le_mul (mul_le_mul hZ hZ (abs_nonneg _) hr) ay (abs_nonneg _) (by positivity)
  have h2 : |Z * (|Z|-|z|) * y| ≤ r * (2 * |t| * r) * r := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hZ hh (abs_nonneg _) hr) hy (abs_nonneg _) (by positivity)
  have h3 : |(Z-z) * |z| * y| ≤ 2 * |t| * r * r * r := by
    rw [abs_mul,abs_mul,abs_abs]
    exact mul_le_mul (mul_le_mul az hz (abs_nonneg _) (by positivity)) hy (abs_nonneg _)
      (by positivity)
  rw [show Z * |Z| * Y - z * |z| * y =
    Z * |Z| * (Y-y) + Z * (|Z|-|z|) * y + (Z-z) * |z| * y by ring]
  apply le_trans (abs_add_le _ _)
  refine le_trans (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3) ?_
  exact le_of_eq (by ring)

theorem torque_lip (v u : Direction) (hu : dot u v = 0) (x : E) (t : ℝ) :
    |torque v u t x - torque v u 0 x| ≤ 6 * |t| * lengthMass x := by
  by_cases h : x = 0
  · simp [h,torque,lengthMass]
  have hr := norm_pos_iff.mpr h
  obtain ⟨L,hL⟩ := rotate_pair v u hu t
  have hz := lin_bound v (L x)
  have hy := lin_bound u (L x)
  rw [(hL x).1,L.norm_map] at hz
  rw [(hL x).2,L.norm_map] at hy
  have h' : |-lin v x| ≤ ‖x‖ := by rw [abs_neg]; exact lin_bound v x
  have hb := triple_shift t (lin_bound v x) (lin_bound u x) hz hy
    (coord_dist (lin_bound v x) (lin_bound u x) t) (coord_dist (lin_bound u x) h' t)
  simp only [torque,coord_zero,← mul_sub,← sub_div,abs_mul,abs_div,abs_of_nonneg (radial_nonneg x),
    abs_pow,abs_norm,lengthMass]
  rw [mul_left_comm (6 * |t|)]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hb) (radial_nonneg _)

def J (v u : Direction) := ∫ x, axialTerm v u x

theorem perp_moment (v u : Direction) (hu : dot u v = 0) : 2 * J v u = J v v := by
  let F (t : ℝ) (x : E) := (torque v u t x - torque v u 0 x) / t
  have hi := torque_int v u hu
  have hm (t) : Integrable (F t) := ((hi t).sub (hi 0)).div_const t
  have hb (t : ℝ) (ht : t ≠ 0) (x : E) : ‖F t x‖ ≤ 6 * lengthMass x := by
    unfold F
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
    linarith only [torque_lip v u hu x t]
  have hz (t : ℝ) : ∫ x, F t x = 0 := by
    obtain ⟨L,h⟩ := torque_transport v u hu t
    unfold F
    rw [integral_div,integral_sub (hi t) (hi 0),h]
    simp only [Function.comp_def, change_var L (torque v u 0),sub_self,zero_div]
  have hl : ∀ᵐ x, Tendsto (fun t => F t x) (𝓝[≠] 0)
      (𝓝 (2 * axialTerm v u x - axialTerm v v x)) := by
    filter_upwards [ae_ne_zero v] with x hx
    simpa only [F,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (torque_deriv v u x hx))
  have hi' : Integrable (fun x => 6 * lengthMass x) := lengthMass_int.const_mul _
  have ht : Tendsto (fun t => ∫ x, F t x) (𝓝[≠] 0)
      (𝓝 (∫ x, 2 * axialTerm v u x - axialTerm v v x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      (fun t => (hm t).aestronglyMeasurable)) ?_ hi' hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ (hb t ht)
  simp_rw [hz] at ht
  rw [integral_sub ((axialTerm_int v u).const_mul _) (axialTerm_int v v),integral_const_mul] at ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)

#print axioms perp_moment
end
end N18.Radial
