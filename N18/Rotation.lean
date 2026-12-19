import N18.Coordinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rotating two coordinates of the radial integral
-/
namespace N18.Radial
open MeasureTheory Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

theorem lin_bound (v : Direction) (x : E) : |lin v x| ≤ ‖x‖ := by
  simpa only [lin,vec_norm,one_mul] using abs_real_inner_le_norm (vec v) x

theorem ae_ne_zero (v : Direction) : ∀ᵐ x : E, lin v x ≠ 0 := by
  let U := LinearMap.ker (innerₛₗ ℝ (vec v))
  have h : U ≠ ⊤ := by
    intro he
    have ha : vec v ∈ U := he.symm ▸ Submodule.mem_top
    change ⟪vec v,vec v⟫_ℝ = 0 at ha
    rw [vec_inner,dot_self] at ha
    exact one_ne_zero ha
  rw [ae_iff]
  simpa only [not_not] using! (volume : Measure E).addHaar_submodule U h

theorem lin_square (x : E) :
    lin first x ^ 2 + lin second x ^ 2 + lin pole x ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [first,second,pole,lin,vec,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

/-- The two coordinates after a planar rotation. -/
def coord (a b t : ℝ) := Real.cos t * a + Real.sin t * b

@[simp] theorem coord_zero (a b : ℝ) : coord a b 0 = a := by simp [coord]

theorem coord_deriv (a b : ℝ) : HasDerivAt (coord a b) b 0 := by
  simpa [coord] using! (((Real.hasDerivAt_cos 0).mul_const a).add
    ((Real.hasDerivAt_sin 0).mul_const b))

theorem coord_dist {a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (t : ℝ) :
    |coord a b t - a| ≤ 2 * |t| * r := by
  have hc : |Real.cos t - 1| ≤ |t| := by simpa using Real.abs_cos_sub_cos_le t 0
  rw [coord,show Real.cos t * a + Real.sin t * b - a =
      (Real.cos t - 1) * a + Real.sin t * b by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul hc ha (abs_nonneg _) (abs_nonneg _)
  have h2 := mul_le_mul (Real.abs_sin_le_abs (x := t)) hb (abs_nonneg _) (abs_nonneg _)
  linarith

theorem rotate (u : Direction) (hu : dot u pole = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x, lin pole (L x) = coord (lin pole x) (lin u x) t ∧
      lin u (L x) = coord (lin u x) (-lin pole x) t := by
  let w := Real.cos (t/2) • vec pole + Real.sin (t/2) • vec u
  have hv : dot pole u = 0 := by simpa [dot,mul_comm] using hu
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner,hu,hv,dot_self]
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t/2)
  have hc : Real.cos t = 2 * Real.cos (t/2)^2 - 1 := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t/2)
  refine ⟨(ℝ ∙ w).reflection.trans (ℝ ∙ vec pole).reflection, fun x => ?_⟩
  simp only [LinearIsometryEquiv.trans_apply,reflect_lin,dot_self,hu,coord]
  simp only [lin,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,id_eq,
    hw,div_one,two_smul ℕ,inner_sub_right,
    inner_add_right,real_inner_smul_right]
  simp only [w,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    vec_inner,hv,hu,dot_self,hs,hc]
  constructor
  · ring
  · linear_combination -2 * ⟪vec u,x⟫_ℝ * Real.sin_sq_add_cos_sq (t/2)

#print axioms rotate
end
end N18.Radial
