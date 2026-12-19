import N18.Radial

/-!
# Uniform random orthogonal frames

Use the operator norm topology on the real orthogonal group in dimension three.
Compactness gives a finite invariant measure. We use inverse frames so left
invariance is enough to change the input direction.
-/
namespace N18.Frames
open N18.Radial MeasureTheory Set Topology Metric
noncomputable section

abbrev Frame := E ≃ₗᵢ[ℝ] E

def op (R : Frame) : E →L[ℝ] E := R.toLinearIsometry.toContinuousLinearMap

scoped instance : TopologicalSpace Frame := TopologicalSpace.induced op inferInstance

theorem embed : IsEmbedding op := by
  refine ⟨⟨rfl⟩,fun a b h => ?_⟩
  ext x i
  exact congrArg (fun f : E →L[ℝ] E => (f x) i) h

scoped instance : T2Space Frame := embed.t2Space
scoped instance : SecondCountableTopology Frame := embed.isInducing.secondCountableTopology

theorem op_cont : Continuous op := continuous_induced_dom

theorem op_apply (R : Frame) (x : E) : op R x = R x := rfl

theorem range_op :
    range op = ⋂ x : E, {f : E →L[ℝ] E | ‖f x‖ = ‖x‖} := by
  ext f
  simp only [mem_range,mem_iInter,mem_setOf_eq]
  constructor
  · rintro ⟨R,rfl⟩ x
    exact R.norm_map x
  · intro hf
    let L : E →ₗᵢ[ℝ] E := ⟨f.toLinearMap,hf⟩
    have hs : Function.Surjective L := LinearMap.surjective_of_injective
      (f := L.toLinearMap) L.injective
    exact ⟨LinearIsometryEquiv.ofSurjective L hs,rfl⟩

scoped instance compact : CompactSpace Frame := by
  constructor
  rw [embed.isCompact_iff,image_univ]
  refine (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset ?_ ?_
  · rw [range_op]
    apply isClosed_iInter
    intro x
    exact isClosed_eq ((continuous_id.clm_apply continuous_const).norm) continuous_const
  · rintro _ ⟨R,rfl⟩
    rw [mem_closedBall,dist_zero_right,op,R.toLinearIsometry.norm_toContinuousLinearMap]

theorem op_inverse (R S : Frame) : ‖op R⁻¹ - op S⁻¹‖ ≤ ‖op R - op S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := (op R - op S).le_opNorm (S.symm x)
  simp only [ContinuousLinearMap.sub_apply,op_apply,S.apply_symm_apply,S.symm.norm_map] at h
  change ‖R.symm x - S.symm x‖ ≤ _
  rw [← R.norm_map (R.symm x - S.symm x),map_sub,R.apply_symm_apply,norm_sub_rev]
  exact h

scoped instance : IsTopologicalGroup Frame where
  continuous_mul := by
    apply embed.isInducing.continuous_iff.mpr
    exact (op_cont.comp continuous_fst).clm_comp (op_cont.comp continuous_snd)
  continuous_inv := by
    apply embed.isInducing.continuous_iff.mpr
    refine continuous_iff_continuousAt.mpr fun R => ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [Metric.eventually_nhds_iff.mpr (by
      exact ⟨ε,hε,fun _ h => h⟩) |>.filter_mono (op_cont.tendsto R)] with S hs
    simp only [Function.comp_apply,dist_eq_norm_sub]
    exact lt_of_le_of_lt (op_inverse S R) (by simpa [dist_eq_norm_sub] using hs)

scoped instance : MeasurableSpace Frame := borel _
scoped instance : BorelSpace Frame := ⟨rfl⟩

def allFrames : TopologicalSpace.PositiveCompacts Frame :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

abbrev uniform : Measure Frame := Measure.haarMeasure allFrames

instance probability : IsProbabilityMeasure uniform := ⟨Measure.haarMeasure_self⟩

theorem change (L : Frame) (f : Frame → ℝ) :
    ∫ R, f (L * R) ∂uniform = ∫ R, f R ∂uniform :=
  (measurePreserving_mul_left uniform L).integral_comp
    (Homeomorph.mulLeft L).measurableEmbedding f

def pull (R : Frame) (x : E) := R.symm x

theorem pull_cont : Continuous (fun z : Frame × E => pull z.1 z.2) :=
  (op_cont.comp continuous_fst.inv).clm_apply continuous_snd

theorem pull_const (x : E) : Continuous (fun R => pull R x) :=
  pull_cont.comp (continuous_id.prodMk continuous_const)

theorem pull_eq (L R : Frame) (x : E) : pull (L * R) x = pull R (L.symm x) := rfl

#print axioms change
end
end N18.Frames
