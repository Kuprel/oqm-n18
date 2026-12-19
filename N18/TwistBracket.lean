import N18.TwistSymmetry
import N18.FrameMoments

/-! # The residual coefficient has both signs -/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section

theorem mass_zero : mass 0 = 63/128 := by
  simp only [mass,twist_eq,zero_mul,add_zero]
  exact prof_mean

theorem polarity_profile {z : ℝ} (hz : |z| ≤ 1) : z * polarity (profile z) = |z| := by
  rcases le_or_gt 0 z with h|h
  · rw [polarity,if_pos (profile_nonneg h (le_trans (le_abs_self z) hz)),mul_one,abs_of_nonneg h]
  · have hn : profile z < 0 := by
      have h2 : 0 ≤ 1-z^2 := by nlinarith [neg_le_abs z]
      unfold profile zonal
      linarith only [h,mul_nonneg (show 0 ≤ (-z)^3 by exact pow_nonneg (by linarith) _) h2,
        show 0 ≤ (-z)^3 by exact pow_nonneg (by linarith) _]
    rw [polarity,if_neg (not_le_of_gt hn),mul_neg_one,abs_of_neg h]

theorem residual_zero : residual 0 = -1/128 := by
  have hi : avg (twist 0) (twist 0) (vec pole) (vec pole) =
      avg (twist 0) (lin pole) (vec pole) (vec pole) + residual 0 :=
    avg_add (twist_cont 0) (continuous_lin pole) (correction_mode 0).1 _ _
  rw [charge_law _ (vec_norm _),mass_zero] at hi
  have hj : avg (twist 0) (lin pole) (vec pole) (vec pole) = 1/2 := by
    rw [← abs_mean]
    unfold zed
    rw [pushpull (continuous_lin pole).abs]
    apply integral_congr_ae
    refine ae_of_all _ fun R => ?_
    simp only [score,twist_eq,zero_mul,add_zero]
    apply polarity_profile
    exact (lin_bound pole _).trans_eq ((R.symm.norm_map _).trans (vec_norm pole))
  linarith

theorem gap_eighth : (∫ R, max (1/8 - |zed R|) 0 ∂uniform) = 1/128 := by
  have he (z : ℝ) : max (1/8-|z|) 0 = max (|z|-1/8) 0 + (1/8-|z|) := by
    rcases le_total |z| (1/8) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),zero_add]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  erw [integral_add (continuous_integrable ((zed_cont.abs.sub continuous_const).max continuous_const))
    ((integrable_const _).sub (continuous_integrable zed_cont.abs)),
    integral_sub (integrable_const _) (continuous_integrable zed_cont.abs),
    tail_mean (by norm_num) (by norm_num),abs_mean,integral_const,probReal_univ,one_smul]
  norm_num

theorem residual_short : 0 ≤ residual (4/15) := by
  let a : ℝ := 4/15
  have hf (R : Frame) : 4*(|profile (zed R)| + max (1/8-|zed R|) 0) ≤
      |twist a (sample R)| + |twist (-a) (sample R)| +
      |mirror a (sample R)| + |mirror (-a) (sample R)| := by
    simp only [mirror,twist_eq,zed,neg_mul,← sub_eq_add_neg]
    exact quartet_floor (by rw [lin_square,sample_unit,one_pow])
  have ht (u : ℝ) : Integrable (fun R => |twist u (sample R)|) uniform :=
    continuous_integrable ((twist_cont u).comp sample_cont).abs
  have hm (u : ℝ) : Integrable (fun R => |mirror u (sample R)|) uniform :=
    continuous_integrable ((mirror_cont u).comp sample_cont).abs
  have hp := continuous_integrable (prof_cont.comp zed_cont).abs
  have hg : Integrable (fun R => max (1/8 - |zed R|) 0) uniform :=
    continuous_integrable ((continuous_const.sub zed_cont.abs).max continuous_const)
  have ha := (ht a).add (ht (-a))
  have hb := ha.add (hm a)
  have hi := integral_mono ((hp.add hg).const_mul 4) (hb.add (hm (-a))) hf
  erw [integral_const_mul,integral_add hp hg,integral_add hb (hm (-a)),
    integral_add ha (hm a),integral_add (ht a) (ht (-a)),mirror_mean,mirror_mean] at hi
  change 4*((∫ R, |profile (zed R)| ∂uniform) + (∫ R, max (1/8-|zed R|) 0 ∂uniform)) ≤
    mass a + mass (-a) + mass a + mass (-a) at hi
  rw [prof_mean,gap_eighth,twist_sign] at hi
  change 0 ≤ residual a
  linarith [remainder_lower a]

#print axioms residual_short
end
end N18.Frames
