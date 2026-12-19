import N18.HarmonicLift
import N18.WaveGain

namespace N18.Frames
open N18.Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem spin_axes : ∃ L : Frame, ∀ x, lin pole (L x) = lin pole x ∧
    lin first (L x) = -lin first x ∧ lin second (L x) = -lin second x := by
  refine ⟨(ℝ ∙ vec pole).reflection,fun x => ?_⟩
  simp only [reflect_lin,dot_self]
  norm_num [first,second,pole,dot]
  ring

theorem flip_axes : ∃ L : Frame, ∀ x, lin pole (L x) = lin pole x ∧
    lin first (L x) = lin second x ∧ lin second (L x) = lin first x := by
  let L := (ℝ ∙ (vec first - vec second))ᗮ.reflection
  have ht : L (vec first) = vec second :=
    Submodule.reflection_sub ((vec_norm _).trans (vec_norm _).symm)
  have he : L (vec second) = vec first := by
    rw [← ht]
    exact Submodule.reflection_reflection _ _
  have hp : L (vec pole) = vec pole := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,vec_inner,vec_inner]
    norm_num [first,second,pole,dot]
  refine ⟨L,fun x => ?_⟩
  unfold lin
  refine ⟨?_,?_,?_⟩
  · simpa only [hp] using L.inner_map_map (vec pole) x
  · simpa only [he] using L.inner_map_map (vec second) x
  · simpa only [ht] using L.inner_map_map (vec first) x

theorem twist_sign (a : ℝ) : mass (-a) = mass a := by
  obtain ⟨L,hL⟩ := spin_axes
  have h (x : E) : twist a (L x) = twist (-a) x := by
    rw [twist_eq,twist_eq,(hL x).1,(hL x).2.1,(hL x).2.2]
    unfold fifth
    ring
  have he := reorient L (fun x => |twist a x|)
  simpa only [h,mass] using he

def mirror (a : ℝ) (x : E) :=
  profile (lin pole x) + a*fifth (lin second x) (lin first x)

theorem mirror_cont (a : ℝ) : Continuous (mirror a) := by
  unfold mirror fifth profile zonal lin
  fun_prop

theorem mirror_mean (a : ℝ) : (∫ R, |mirror a (sample R)| ∂uniform) = mass a := by
  obtain ⟨L,hL⟩ := flip_axes
  have h (x : E) : twist a (L x) = mirror a x := by
    rw [twist_eq,(hL x).1,(hL x).2.1,(hL x).2.2]
    rfl
  have he := reorient L (fun x => |twist a x|)
  simpa only [h,mass] using he

theorem mass_floor (a : ℝ) : (∫ R, |profile (zed R)| ∂uniform) ≤ mass a := by
  have hl (R : Frame) : 2*|profile (zed R)| ≤
      |twist a (sample R)|+|twist (-a) (sample R)| := by
    have hi := abs_add_le (twist a (sample R)) (twist (-a) (sample R))
    have hj : twist a (sample R) + twist (-a) (sample R) = 2*profile (zed R) := by
      rw [twist_eq,twist_eq,zed]
      ring
    rwa [hj,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hi
  have ha (u : ℝ) : Integrable (fun R => |twist u (sample R)|) uniform :=
    continuous_integrable ((twist_cont u).comp sample_cont).abs
  have hb : Integrable (fun R => 2*|profile (zed R)|) uniform :=
    (continuous_integrable (prof_cont.comp zed_cont).abs).const_mul _
  have hi := integral_mono hb ((ha a).add (ha (-a))) hl
  erw [integral_const_mul,integral_add (ha a) (ha (-a))] at hi
  change 2*(∫ R, |profile (zed R)| ∂uniform) ≤ mass a + mass (-a) at hi
  rw [twist_sign] at hi
  linarith

#print axioms mass_floor
end
end N18.Frames
