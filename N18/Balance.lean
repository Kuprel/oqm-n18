import N18.Stein

namespace N18.Frames
open N18.Radial MeasureTheory Filter Set
open scoped Topology
noncomputable section

variable {f g : ℝ → ℝ} {C : ℝ}

theorem velocity_int (hf : Continuous f) (hg : Measurable g)
    (hb : ∀ z, |z| ≤ 1 → |g z| ≤ C) (u : Direction) :
    Integrable (velocity f g u) uniform := by
  have hu : Continuous (fun R => lin u (sample R)) := (continuous_lin u).comp sample_cont
  have hi := continuous_integrable (zed_cont.neg.mul (hf.comp zed_cont))
  refine hi.add ?_
  have hm := (hg.comp zed_cont.measurable).aestronglyMeasurable (μ := uniform)
  apply (integrable_const C).mono' (((hu.pow 2).aestronglyMeasurable).mul hm)
  refine ae_of_all _ fun R => ?_
  have ht : |lin u (sample R)| ≤ 1 := (lin_bound u _).trans_eq (sample_unit R)
  change ‖lin u (sample R)^2 * g (zed R)‖ ≤ C
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hle : lin u (sample R)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ht
  exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans (hb _ (zed_bound R))

theorem balance (hf : ∀ z, HasDerivAt f (g z) z) (hg : Measurable g)
    (hb : ∀ z, |z| ≤ 1 → |f z| ≤ C) (hb' : ∀ z, |z| ≤ 1 → |g z| ≤ C) :
    (∫ R, ((1-zed R^2) * g (zed R) - 2*zed R*f (zed R)) ∂uniform) = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hl (z w : ℝ) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
      |f z - f w| ≤ C * |z-w| := by
    have hgb (x : ℝ) (h : x ∈ Icc (-1 : ℝ) 1) : ‖g x‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact hb' x (abs_le.mpr h)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hf x).hasDerivWithinAt) hgb (convex_Icc (-1 : ℝ) 1)
        (mem_Icc.mpr (abs_le.mp hw)) (mem_Icc.mpr (abs_le.mp hz))
  have h1 : dot first pole = 0 := by norm_num [dot,first,pole]
  have h2 : dot second pole = 0 := by norm_num [dot,second,pole]
  have he (R : Frame) : (1-zed R^2) * g (zed R) - 2*zed R*f (zed R) =
      velocity f g first R + velocity f g second R := by
    have hs := lin_square (sample R)
    rw [sample_unit,one_pow] at hs
    unfold velocity zed
    linear_combination -g (lin pole (sample R)) * hs
  simp_rw [he]
  rw [integral_add (velocity_int hc hg hb' first) (velocity_int hc hg hb' second),
    vanishing hf hb hl first h1,vanishing hf hb hl second h2,zero_add]

theorem cap_mean {b : ℝ} (h : 0 ≤ b) (h' : b < 1) :
    (∫ R, max (zed R-b) 0 ∂uniform) = (1-b)^2/4 := by
  have hg : Measurable (slopeP b) := by
    unfold slopeP
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hi := balance (potential_deriv h h') hg (fun z _ => potential_bound h h' z)
    (fun z _ => by simpa [Real.norm_eq_abs] using
      (slopeP_bound h h' z).trans (by norm_num : (1:ℝ) ≤ 2))
  simp_rw [potential_equation h h'] at hi
  have h0 : Continuous (fun R => 4*max (zed R-b) 0) :=
    continuous_const.mul ((zed_cont.sub continuous_const).max continuous_const)
  rw [integral_sub (continuous_integrable h0) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hi
  linarith

theorem tail_mean {b : ℝ} (h : 0 ≤ b) (h' : b < 1) :
    (∫ R, max (|zed R|-b) 0 ∂uniform) = (1-b)^2/2 := by
  have he (z : ℝ) : max (|z|-b) 0 = max (z-b) 0 + max (-z-b) 0 := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz,max_eq_right (show -z-b ≤ 0 by linarith),add_zero]
    · rw [abs_of_nonpos hz,max_eq_right (show z-b ≤ 0 by linarith),zero_add]
  have ha := zed_rev (fun z => max (z-b) 0)
  simp_rw [he]
  erw [integral_add (continuous_integrable ((zed_cont.sub continuous_const).max continuous_const))
    (continuous_integrable ((zed_cont.neg.sub continuous_const).max continuous_const)),ha,
    cap_mean h h']
  ring

theorem abs_mean : (∫ R, |zed R| ∂uniform) = 1/2 := by
  have he (R : Frame) : max |zed R| 0 = |zed R| := max_eq_left (abs_nonneg _)
  simpa only [he,sub_zero,one_pow] using tail_mean le_rfl (by norm_num : (0:ℝ)<1)

#print axioms abs_mean
end
end N18.Frames
