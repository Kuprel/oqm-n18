import N18.FrameLaw
import N18.CapPotential

/-!
# Integrating a function of one coordinate

Two infinitesimal planar rotations give the integration-by-parts identity
for a uniformly random point on the two-sphere.
-/
namespace N18.Frames
open N18.Radial MeasureTheory Filter Set
open scoped Topology
noncomputable section

def turn (f : ℝ → ℝ) (u : Direction) (t : ℝ) (R : Frame) :=
  coord (lin u (sample R)) (-zed R) t * f (coord (zed R) (lin u (sample R)) t)

def velocity (f g : ℝ → ℝ) (u : Direction) (R : Frame) :=
  -zed R * f (zed R) + lin u (sample R)^2 * g (zed R)

variable {f g : ℝ → ℝ} {C : ℝ}

theorem turn_int (hf : Continuous f) (u : Direction) (t : ℝ) :
    Integrable (turn f u t) uniform := by
  apply continuous_integrable
  have ht := zed_cont
  have hs := (continuous_lin u).comp sample_cont
  unfold turn coord
  simp only [Function.comp_def] at hs
  fun_prop

theorem turn_constant (f : ℝ → ℝ) (u : Direction) (hu : dot u pole = 0) (t : ℝ) :
    (∫ R, turn f u t R ∂uniform) = ∫ R, turn f u 0 R ∂uniform := by
  obtain ⟨L,h⟩ := rotate u hu t
  have he := reorient L (fun x => lin u x * f (lin pole x))
  simp only [(h _).1,(h _).2] at he
  simpa only [turn,zed,coord_zero] using he

theorem turn_limit (hf : ∀ z, HasDerivAt f (g z) z) (u : Direction) (R : Frame) :
    HasDerivAt (fun t => turn f u t R) (velocity f g u R) 0 := by
  have h := (coord_deriv (lin u (sample R)) (-zed R)).mul
    ((hf _).comp 0 (coord_deriv (zed R) (lin u (sample R))))
  simp only [Function.comp_apply,coord_zero] at h
  convert h using 1 <;> first | rfl | (unfold velocity; ring)

theorem turn_estimate (hb : ∀ z, |z| ≤ 1 → |f z| ≤ C)
    (hl : ∀ z w, |z| ≤ 1 → |w| ≤ 1 → |f z - f w| ≤ C * |z-w|)
    (u : Direction) (hu : dot u pole = 0) (t : ℝ) (R : Frame) :
    |turn f u t R - turn f u 0 R| ≤ 4*C*|t| := by
  let z := zed R
  let y := lin u (sample R)
  let Y := coord y (-z) t
  let Z := coord z y t
  have hz : |z| ≤ 1 := zed_bound _
  have hy : |y| ≤ 1 := (lin_bound u _).trans_eq (sample_unit R)
  obtain ⟨L,h⟩ := rotate u hu t
  have hZ : |Z| ≤ 1 := by
    change |coord (lin pole _) (lin u _) t| ≤ 1
    rw [← (h (sample R)).1]
    exact (lin_bound _ _).trans_eq ((L.norm_map _).trans (sample_unit R))
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hb z hz)
  have h1 := mul_le_mul (coord_dist hy (by simpa using hz : |-z| ≤ 1) t)
    (hb Z hZ) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hy ((hl Z z hZ hz).trans
    (mul_le_mul_of_nonneg_left (coord_dist hz hy t) h0)) (abs_nonneg _) (by norm_num)
  simp only [turn,coord_zero]
  change |Y*f Z - y*f z| ≤ _
  rw [show Y*f Z-y*f z=(Y-y)*f Z+y*(f Z-f z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h1,h2]

theorem vanishing (hf : ∀ z, HasDerivAt f (g z) z)
    (hb : ∀ z, |z| ≤ 1 → |f z| ≤ C)
    (hl : ∀ z w, |z| ≤ 1 → |w| ≤ 1 → |f z - f w| ≤ C * |z-w|)
    (u : Direction) (hu : dot u pole = 0) :
    ∫ R, velocity f g u R ∂uniform = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  let D (t : ℝ) (R : Frame) := (turn f u t R - turn f u 0 R)/t
  have hi (t : ℝ) : Integrable (D t) uniform :=
    ((turn_int hc u t).sub (turn_int hc u 0)).div_const _
  have hz (t : ℝ) : ∫ R, D t R ∂uniform = 0 := by
    unfold D
    rw [integral_div,integral_sub (turn_int hc _ _) (turn_int hc _ _),turn_constant f u hu,
      sub_self,zero_div]
  have hd : ∀ᵐ R ∂uniform, Tendsto (fun t => D t R) (𝓝[≠] 0) (𝓝 (velocity f g u R)) := by
    exact ae_of_all _ (fun R => by
      simpa only [D,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (turn_limit hf u R)))
  have ht : Tendsto (fun t => ∫ R, D t R ∂uniform) (𝓝[≠] 0)
      (𝓝 (∫ R, velocity f g u R ∂uniform)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 4*C)
      (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) ?_ (integrable_const _) hd
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun R => ?_
    unfold D
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
    exact turn_estimate hb hl u hu t R
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

#print axioms vanishing
end
end N18.Frames
