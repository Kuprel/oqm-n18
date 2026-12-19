import N18.Upper
import N18.Overlap

/-!
# Integrating an absolute value times a square

Differentiate the invariant integral of y z |z|, scaled to be homogeneous
of degree one. For perpendicular unit directions the resulting identity
relates the transverse moment to the axial one.
-/
namespace N18.Radial
open MeasureTheory Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

theorem rotate_pair (v u : Direction) (hu : dot u v = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x, lin v (L x) = coord (lin v x) (lin u x) t ∧
      lin u (L x) = coord (lin u x) (-lin v x) t := by
  let w := Real.cos (t/2) • vec v + Real.sin (t/2) • vec u
  have hv : dot v u = 0 := by simpa [dot,mul_comm] using hu
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner,hu,hv,dot_self]
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t/2)
  have hc : Real.cos t = 2 * Real.cos (t/2)^2 - 1 := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t/2)
  refine ⟨(ℝ ∙ w).reflection.trans (ℝ ∙ vec v).reflection, fun x => ?_⟩
  simp only [LinearIsometryEquiv.trans_apply,reflect_lin,dot_self,hu,coord]
  simp only [lin,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,id_eq,
    hw,div_one,two_smul ℕ,inner_sub_right,
    inner_add_right,real_inner_smul_right]
  simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    vec_inner,hv,hu,dot_self,hs,hc]
  constructor
  · ring
  · linear_combination -2 * ⟪vec u,x⟫_ℝ * Real.sin_sq_add_cos_sq (t/2)


def momentTerm (z y r : ℝ) : ℝ := |z| * (y/r)^2

theorem momentTerm_nonneg (z y r : ℝ) : 0 ≤ momentTerm z y r :=
  mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem momentTerm_le {z y r : ℝ} (hy : |y| ≤ r) : momentTerm z y r ≤ |z| := by
  by_cases h : r = 0
  · simp [momentTerm,h]
  have hr : 0 < r := lt_of_le_of_ne ((abs_nonneg y).trans hy) (Ne.symm h)
  have hl : |y/r| ≤ 1 := by rw [abs_div,abs_of_pos hr,div_le_one hr]; exact hy
  exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [abs_nonneg (y/r),sq_abs (y/r)])

def axialTerm (v u : Direction) (x : E) :=
  radial x * momentTerm (lin v x) (lin u x) ‖x‖

theorem axialTerm_int (v u : Direction) : Integrable (axialTerm v u) := by
  apply (int_charge v).abs.mono'
  · apply Measurable.aestronglyMeasurable
    unfold axialTerm momentTerm lin radial
    fun_prop
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs,axialTerm,charge,abs_mul,abs_mul,abs_of_nonneg (momentTerm_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (momentTerm_le (lin_bound u x)) (abs_nonneg _)

def torque (v u : Direction) (t : ℝ) (x : E) :=
  let z := coord (lin v x) (lin u x) t
  let y := coord (lin u x) (-lin v x) t
  radial x * (z * |z| * y / ‖x‖^2)

theorem abs_derivative {z y : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t => coord z y t * |coord z y t|) (2 * |z| * y) 0 := by
  have h := coord_deriv z y
  have h2 := h.mul h
  rcases lt_or_gt_of_ne hz with h1|h1
  · rw [abs_of_neg h1,show 2 * -z * y = -(y * coord z y 0 + coord z y 0 * y) by
         rw [coord_zero]; ring]
    refine h2.neg.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds
      (show coord z y 0 < 0 by simpa))] with t ht
    change coord z y t < 0 at ht
    simp [abs_of_neg ht]
  · rw [abs_of_pos h1,show 2 * z * y = y * coord z y 0 + coord z y 0 * y by
         rw [coord_zero]; ring]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds
      (show 0 < coord z y 0 by simpa))] with t ht
    change 0 < coord z y t at ht
    simp [abs_of_pos ht]

theorem torque_deriv (v u : Direction) (x : E) (hz : lin v x ≠ 0) :
    HasDerivAt (fun t => torque v u t x)
      (2 * axialTerm v u x - axialTerm v v x) 0 := by
  have he := ((((abs_derivative (y := lin u x) hz).mul
    (coord_deriv (lin u x) (-lin v x))).div_const (‖x‖^2)).const_mul (radial x))
  convert he using 1 <;> try rfl
  simp only [axialTerm,momentTerm,coord_zero]
  ring

theorem torque_transport (v u : Direction) (hu : dot u v = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, torque v u t = torque v u 0 ∘ L := by
  obtain ⟨L,h⟩ := rotate_pair v u hu t
  refine ⟨L,?_⟩
  funext x
  simp only [Function.comp_apply,torque,coord_zero,radial,L.norm_map,(h x).1,(h x).2]

#print axioms torque_deriv
#print axioms torque_transport
end
end N18.Radial
