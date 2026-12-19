import N18.Frames
import N18.Rotation

/-! # Averaging over orthogonal frames -/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem continuous_integrable {f : Frame → ℝ} (h : Continuous f) : Integrable f uniform :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def sample (R : Frame) := R (vec pole)

theorem sample_unit (R : Frame) : ‖sample R‖ = 1 := by
  rw [sample,R.norm_map,vec_norm]

theorem sample_cont : Continuous sample := op_cont.clm_apply continuous_const

theorem pushpull {f : E → ℝ} (hf : Continuous f) :
    (∫ R, f (sample R) ∂uniform) = ∫ R, f (pull R (vec pole)) ∂uniform := by
  let g (R S : Frame) := f (pull R (sample S))
  have hc : Continuous (Function.uncurry g) :=
    hf.comp (pull_cont.comp (continuous_fst.prodMk (sample_cont.comp continuous_snd)))
  have hi : Integrable (Function.uncurry g) (uniform.prod uniform) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 (R) : (∫ S, g R S ∂uniform) = ∫ S, f (sample S) ∂uniform :=
    change R.symm (fun S => f (sample S))
  have h2 (S) : (∫ R, g R S ∂uniform) = ∫ R, f (pull R (vec pole)) ∂uniform := by
    rw [← change S (g · S)]
    simp only [g,sample,pull_eq,S.symm_apply_apply]
  have h := integral_integral_swap hi
  simpa only [h1,h2,integral_const,probReal_univ,one_smul] using h

theorem reorient (L : Frame) (f : E → ℝ) :
    (∫ R, f (L (sample R)) ∂uniform) = ∫ R, f (sample R) ∂uniform :=
  change L (fun R => f (sample R))

def zed (R : Frame) := lin pole (sample R)

theorem zed_cont : Continuous zed := (continuous_lin pole).comp sample_cont

theorem zed_bound (R : Frame) : |zed R| ≤ 1 :=
  (lin_bound pole (sample R)).trans_eq (sample_unit R)

theorem zed_rev (f : ℝ → ℝ) :
    (∫ R, f (-zed R) ∂uniform) = ∫ R, f (zed R) ∂uniform := by
  have hi := reorient (LinearIsometryEquiv.neg ℝ (E := E)) (fun x => f (lin pole x))
  have hn (x : E) : (LinearIsometryEquiv.neg ℝ (E := E)) x = -x := rfl
  simpa only [lin,inner_neg_right,zed,hn] using hi

#print axioms pushpull
end
end N18.Frames
