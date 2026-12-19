import N18.Latitude

namespace N18.Radial
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem mixed_zero_meas (u : Direction) : Measurable (mixed u 0) := by
  unfold mixed coord ratio lin radial
  fun_prop

theorem mixed_zero_int (u : Direction) : Integrable (mixed u 0) := by
  apply (int_charge u).abs.mono' (mixed_zero_meas u).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  simp only [mixed,coord_zero,Real.norm_eq_abs,charge,← mul_assoc,abs_mul]
  exact mul_le_of_le_one_right (by positivity) (ratio_bound (norm_nonneg _) _)

theorem mixed_eq (u : Direction) (hu : dot u pole = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, mixed u t = mixed u 0 ∘ L := by
  obtain ⟨L,h⟩ := rotate u hu t
  refine ⟨L,?_⟩
  funext x
  simp only [Function.comp_apply,mixed,coord_zero,radial,L.norm_map,(h x).1,(h x).2]

theorem average_delta (u : Direction) (hu : dot u pole = 0) :
    Integrable (delta u) ∧ ∫ x, delta u x = 0 := by
  let F (t : ℝ) (x : E) := (mixed u t x - mixed u 0 x) / t
  have hi (t : ℝ) : Integrable (mixed u t) := by
    obtain ⟨L,h⟩ := mixed_eq u hu t
    rw [h]
    exact L.measurePreserving.integrable_comp_of_integrable (mixed_zero_int u)
  have hm (t) : Integrable (F t) :=
    ((hi t).sub (mixed_zero_int u)).div_const t
  have hb (t : ℝ) (ht : t ≠ 0) (x : E) : ‖F t x‖ ≤ 6 * lengthMass x := by
    unfold F
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
    linarith only [mixed_lip u x t]
  have hz (t : ℝ) : ∫ x, F t x = 0 := by
    obtain ⟨L,h⟩ := mixed_eq u hu t
    unfold F
    rw [integral_div,integral_sub (hi t) (hi 0),h]
    simp only [Function.comp_def, change_var L (mixed u 0),sub_self,zero_div]
  have hl : ∀ᵐ x, Tendsto (fun t => F t x) (𝓝[≠] 0) (𝓝 (delta u x)) := by
    filter_upwards [ae_ne_zero pole] with x hx
    simpa only [F,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (mixed_deriv u x hx))
  have hi' : Integrable (fun x => 6 * lengthMass x) := lengthMass_int.const_mul _
  have ht : Tendsto (fun t => ∫ x, F t x) (𝓝[≠] 0) (𝓝 (∫ x, delta u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      (fun t => (hm t).aestronglyMeasurable)) ?_ hi' hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ (hb t ht)
  simp_rw [hz] at ht
  refine ⟨hi'.mono' ?_ ?_, (tendsto_nhds_unique ht tendsto_const_nhds)⟩
  · apply Measurable.aestronglyMeasurable
    unfold delta ratio radial lin
    fun_prop
  · filter_upwards [hl] with x hx
    apply le_of_tendsto hx.norm
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hb t ht x

theorem identity (x : E) :
    lengthMass x = delta first x + delta second x + 2 * |charge pole x| := by
  by_cases h : x = 0
  · simp [h,lengthMass,delta,charge,lin]
  have hp := norm_pos_iff.mpr h
  have ha : ‖x‖ + |lin pole x| ≠ 0 := by positivity
  have hs := lin_square x
  unfold lengthMass delta ratio charge
  rw [abs_mul,abs_of_nonneg (radial_nonneg _)]
  have he := sq_abs (lin pole x)
  field_simp
  linear_combination -radial x * ‖x‖ * hs -
    radial x * (2 * |lin pole x| + 3 * ‖x‖) * he

theorem meanLength : ∫ x, lengthMass x = 2 * total pole := by
  obtain ⟨hx,hex⟩ := average_delta first (by norm_num [first,pole,dot])
  obtain ⟨hy,hey⟩ := average_delta second (by norm_num [second,pole,dot])
  have hxy : Integrable (fun x => delta first x + delta second x) := hx.add hy
  simp_rw [fun x => identity x]
  rw [integral_add hxy ((int_charge pole).abs.const_mul _),integral_add hx hy,
    integral_const_mul,hex,hey,zero_add,zero_add]
  rfl

#print axioms meanLength
end
end N18.Radial
