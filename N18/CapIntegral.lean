import N18.CapRotation

namespace N18.Radial
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

theorem driftP_zero {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) (u : Direction) (hu : dot u pole = 0) :
    Integrable (driftP b u) ∧ ∫ x, driftP b u x = 0 := by
  let F (t : ℝ) (x : E) := (turnP b u t x - turnP b u 0 x) / t
  have hi (t : ℝ) : Integrable (turnP b u t) := by
    obtain ⟨L,h⟩ := turnP_eq b u hu t
    rw [h]
    exact L.measurePreserving.integrable_comp_of_integrable (turnP_int h0 h1 u)
  have hm (t) : Integrable (F t) :=
    ((hi t).sub (turnP_int h0 h1 u)).div_const t
  have hb (t : ℝ) (ht : t ≠ 0) (x : E) : ‖F t x‖ ≤ 6 * lengthMass x := by
    unfold F
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
    linarith only [turnP_lip h0 h1 u x t]
  have hz (t : ℝ) : ∫ x, F t x = 0 := by
    obtain ⟨L,h⟩ := turnP_eq b u hu t
    unfold F
    rw [integral_div,integral_sub (hi t) (hi 0),h]
    simp only [Function.comp_def, change_var L (turnP b u 0),sub_self,zero_div]
  have hl : ∀ᵐ x, Tendsto (fun t => F t x) (𝓝[≠] 0) (𝓝 (driftP b u x)) := by
    filter_upwards [ae_ne_zero pole] with x hx
    simpa only [F,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (turnP_deriv h0 h1 u x))
  have hi' : Integrable (fun x => 6 * lengthMass x) := lengthMass_int.const_mul _
  have ht : Tendsto (fun t => ∫ x, F t x) (𝓝[≠] 0) (𝓝 (∫ x, driftP b u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      (fun t => (hm t).aestronglyMeasurable)) ?_ hi' hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ (hb t ht)
  simp_rw [hz] at ht
  refine ⟨hi'.mono' ?_ ?_, (tendsto_nhds_unique ht tendsto_const_nhds)⟩
  · apply Measurable.aestronglyMeasurable
    have hc : Continuous (potential b) := continuous_iff_continuousAt.mpr fun x =>
      (potential_deriv h0 h1 x).continuousAt
    have hs : Measurable (slopeP b) := by
      unfold slopeP
      exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
        (by fun_prop)
    unfold driftP radial lin
    fun_prop
  · filter_upwards [hl] with x hx
    apply le_of_tendsto hx.norm
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb t ht x


def cap (v : Direction) (b : ℝ) (x : E) :=
  max (charge v x - b * lengthMass x) 0

theorem cap_int (v : Direction) (b : ℝ) : Integrable (cap v b) :=
  ((int_charge v).sub (lengthMass_int.const_mul b)).pos_part

theorem cap_point {b : ℝ} (h : 0 ≤ b) (h' : b < 1) (x : E) :
    driftP b first x + driftP b second x =
      4 * cap pole b x - (1-b)^2 * lengthMass x := by
  by_cases hx : x = 0
  · simp [driftP,hx,lin,cap,charge,lengthMass]
  have hr := norm_pos_iff.mpr hx
  let z := lin pole x / ‖x‖
  have hc : cap pole b x = lengthMass x * max (z-b) 0 := by
    have hn : 0 ≤ lengthMass x := mul_nonneg (radial_nonneg x) hr.le
    rw [cap,mul_max_of_nonneg _ _ hn,mul_zero,mul_sub]
    have he : lengthMass x * z = charge pole x := by
      unfold lengthMass z charge
      field_simp
    rw [he,mul_comm (lengthMass x) b]
  rw [hc, mul_left_comm (4:ℝ), mul_comm ((1-b)^2),
    ← mul_sub,← potential_equation h h']
  unfold driftP lengthMass z
  field_simp
  linear_combination radial x * slopeP b (lin pole x / ‖x‖) * lin_square x

theorem cap_total (v : Direction) {b : ℝ} (h : 0 ≤ b) (h' : b < 1) :
    ∫ x, cap v b x = (1-b)^2 * total pole / 2 := by
  have he : ∫ x, cap v b x = ∫ x, cap pole b x := by
    let L := (ℝ ∙ (vec v - vec pole))ᗮ.reflection
    have hL : L (vec v) = vec pole :=
      Submodule.reflection_sub ((vec_norm v).trans (vec_norm pole).symm)
    rw [← change_var L (cap pole b)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [cap,charge,lengthMass,radial,lin,L.norm_map,← hL,L.inner_map_map]
  obtain ⟨ha,ea⟩ := driftP_zero h h' first (by norm_num [dot,first,pole])
  obtain ⟨hb,eb⟩ := driftP_zero h h' second (by norm_num [dot,second,pole])
  have ht := integral_add ha hb
  simp only [ea,eb,cap_point h h',zero_add] at ht
  rw [integral_sub ((cap_int pole b).const_mul _) (lengthMass_int.const_mul _),
    integral_const_mul,integral_const_mul,meanLength] at ht
  rw [he]
  linarith only [ht]

#print axioms cap_total
end
end N18.Radial
