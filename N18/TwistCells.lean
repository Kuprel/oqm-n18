import N18.TwistBlend
import N18.Coordinates

/-! # Finite partitions of the rotated polynomial responses -/
namespace N18.Frames
open N18.Radial MeasureTheory Set
open scoped RealInnerProductSpace Classical
noncomputable section

variable (D : Finset Direction) (a : ℝ)

def field (v : Direction) (R : Frame) := twist a (pull R (vec v))
def bit (v : Direction) (R : Frame) : Bool := decide (0 ≤ field a v R)

theorem field_cont (v : Direction) : Continuous (field a v) :=
  (twist_cont a).comp (pull_const (vec v))

theorem field_abs (ha : |a| ≤ 1/2) (v : Direction) (R : Frame) : |field a v R| ≤ 183/200 :=
  twist_bound ((R.symm.norm_map _).trans (vec_norm v)) ha

def region (k : Pattern D) := {R : Frame | (fun u : D => bit a u.val R) = k}

theorem region_meas (k : Pattern D) : MeasurableSet (region D a k) := by
  have hm (u : D) : Measurable (bit a u.val) := by
    have h : bit a u.val = (fun R => if 0 ≤ field a u.val R then true else false) := by
      funext R
      unfold bit
      split <;> simp_all
    rw [h]
    exact Measurable.ite (measurableSet_le measurable_const (field_cont _ _).measurable)
      measurable_const measurable_const
  exact (measurable_pi_lambda _ hm) (measurableSet_singleton k)

def block (k : Pattern D) (f : Frame → ℝ) := ∫ R, (region D a k).indicator f R ∂uniform

theorem block_sum (f : Frame → ℝ) (hf : Integrable f uniform) :
    (∑ k, block D a k f) = ∫ R, f R ∂uniform := by
  unfold block
  rw [← integral_finsetSum _ (fun k _ => hf.indicator (region_meas _ _ _))]
  apply integral_congr_ae
  refine ae_of_all _ fun R => ?_
  dsimp only
  rw [Finset.sum_eq_single_of_mem (fun u : D => bit a u.val R) (Finset.mem_univ _)]
  · exact indicator_of_mem (show R ∈ region D a (fun u => bit a u.val R) from rfl) _
  · intro j _ hj
    exact indicator_of_notMem (show R ∉ region D a j from Ne.symm hj) _

theorem block_mono (k : Pattern D) {f g : Frame → ℝ} (hf : Integrable f uniform)
    (hg : Integrable g uniform) (h : ∀ R, f R ≤ g R) : block D a k f ≤ block D a k g := by
  refine integral_mono (hf.indicator (region_meas _ _ _)) (hg.indicator (region_meas _ _ _)) ?_
  intro R
  by_cases hR : R ∈ region D a k <;> simp [hR,h]

def lump (k : Pattern D) (u : Direction) := block D a k (field a u)

theorem lump_moment (u v : Direction) (hv : v ∈ D) :
    (∑ k, lump D a k u * sign (answer D k v)) =
      avg (twist a) (twist a) (vec u) (vec v) := by
  rw [avg,← block_sum D a _ (score_int (twist_cont a) (twist_cont a) (vec u) (vec v))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold lump block
  rw [← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun R => ?_
  by_cases hr : R ∈ region D a k
  · have he : sign (answer D k v) = polarity (field a v R) := by
      change (fun u : D => bit a u.val R) = k at hr
      rw [← hr]
      simp [answer,hv,bit,sign,polarity]
    simp only [indicator_of_mem hr,he]
    rfl
  · simp [hr]

theorem lump_abs (k : Pattern D) (u : Direction) (hu : u ∈ D) :
    |lump D a k u| = lump D a k u * sign (answer D k u) := by
  have hn : 0 ≤ lump D a k u * sign (answer D k u) := by
    unfold lump block
    rw [← integral_mul_const]
    apply integral_nonneg
    intro R
    by_cases hr : R ∈ region D a k
    · simp only [indicator_of_mem hr,Pi.zero_apply]
      change (fun u : D => bit a u.val R) = k at hr
      rw [← hr]
      simp only [answer,hu,↓reduceDIte,sign,bit,decide_eq_true_eq]
      split <;> simp_all <;> linarith
    · simp [hr]
  cases h : answer D k u <;> simp [h,sign] at hn ⊢ <;> exact hn

#print axioms lump_moment
end
end N18.Frames
