import N18.TorqueIntegral
import Mathlib.Tactic.FinCases

/-!
# Mixed third moments
-/
namespace N18.Radial
open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem dot_comm (u v : Direction) : dot u v = dot v u := by
  unfold dot
  ring

theorem exists_perp (v u : Direction) (h : (dot u v)^2 ≠ 1) :
    ∃ (w : Direction) (k : ℝ), dot w v = 0 ∧ k^2 = 1 - dot u v ^ 2 ∧
      ∀ x, lin u x = dot u v * lin v x + k * lin w x := by
  let d := dot u v
  have hd := dot_bounds u v
  have hs : 0 < 1 - d^2 := sub_pos.mpr (lt_of_le_of_ne (by unfold d; nlinarith) h)
  let k := Real.sqrt (1-d^2)
  have hk : k^2 = 1 - d^2 := Real.sq_sqrt hs.le
  have hn : k ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hq : ((u.x-d*v.x)/k)^2 + ((u.y-d*v.y)/k)^2 + ((u.z-d*v.z)/k)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (pow_ne_zero _ hn),one_mul,hk]
    have e : d = u.x*v.x + u.y*v.y + u.z*v.z := rfl
    linear_combination u.unit + d^2 * v.unit + 2 * d * e
  let w : Direction := ⟨(u.x-d*v.x)/k,(u.y-d*v.y)/k,(u.z-d*v.z)/k,hq⟩
  refine ⟨w,k,?_,hk,fun x => ?_⟩
  · simp only [dot,w]
    field_simp
    have e : d = u.x*v.x + u.y*v.y + u.z*v.z := rfl
    linear_combination -e - d * v.unit
  · have e : vec u = d • vec v + k • vec w := by
      ext i
      fin_cases i <;> simp [vec,w] <;> field_simp <;> ring
    unfold lin
    rw [e,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem axialTerm_reflect (v u : Direction) (x : E) :
    axialTerm v u ((ℝ ∙ vec v).reflection x) =
    radial x * momentTerm (lin v x) (2 * lin v x * dot u v - lin u x) ‖x‖ := by
  simp only [axialTerm,radial,reflect_lin,dot_self,LinearIsometryEquiv.norm_map]
  rw [show 2 * lin v x * 1 - lin v x = lin v x by ring]

theorem expand_moment (v u w : Direction) (k : ℝ)
    (he : ∀ x, lin u x = dot u v * lin v x + k * lin w x) :
    J v u = (dot u v)^2 * J v v + k^2 * J v w := by
  let L := (ℝ ∙ vec v).reflection
  have h (x) : axialTerm v u x + axialTerm v u (L x) =
      2 * (dot u v)^2 * axialTerm v v x + 2 * k^2 * axialTerm v w x := by
    rw [axialTerm_reflect]
    unfold axialTerm momentTerm
    rw [he]
    ring
  have hi := (L.measurePreserving.integrable_comp_of_integrable (axialTerm_int v u))
  have hi' : Integrable (fun x => axialTerm v u (L x)) := hi
  have hh := congrArg (fun f : E → ℝ => ∫ x, f x) (funext h)
  rw [integral_add (axialTerm_int v u) hi',change_var L (axialTerm v u),
    integral_add ((axialTerm_int v v).const_mul _) ((axialTerm_int v w).const_mul _),
    integral_const_mul, integral_const_mul] at hh
  unfold J
  linarith only [hh]

theorem general_moment (v u : Direction) : 2 * J v u = (1 + dot u v ^ 2) * J v v := by
  by_cases h : dot u v ^ 2 = 1
  · have e : vec u = dot u v • vec v := by
      have ez : ‖vec u - dot u v • vec v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
          vec_inner,dot_self,dot_comm v u]
        linarith only [h]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ez))
    have he (x) : lin u x = dot u v * lin v x + 0 * lin v x := by
      rw [zero_mul,add_zero,lin,e,real_inner_smul_left]
      rfl
    rw [expand_moment v u v 0 he,h]
    ring
  obtain ⟨w,k,hw,hk,he⟩ := exists_perp v u h
  rw [expand_moment v u w k he,hk]
  linear_combination (1 - dot u v ^ 2) * perp_moment v w hw

theorem mixed_moment (v u : Direction) :
    J v u = (1 + dot u v ^ 2) * total pole / 4 := by
  have e (x : E) : axialTerm v first x + axialTerm v second x + axialTerm v pole x =
      |charge v x| := by
    by_cases hx : x = 0
    · simp [hx,axialTerm,charge,lin,momentTerm]
    unfold axialTerm charge momentTerm
    rw [abs_mul,abs_of_nonneg (radial_nonneg _)]
    field_simp [(norm_pos_iff.mpr hx).ne']
    linear_combination radial x * |lin v x| * lin_square x
  have ha : Integrable (fun x => axialTerm v first x + axialTerm v second x) :=
    (axialTerm_int v first).add (axialTerm_int v second)
  have hsum : J v first + J v second + J v pole = total pole := by
    unfold J
    rw [← integral_add (axialTerm_int v first) (axialTerm_int v second),
      ← integral_add ha (axialTerm_int v pole)]
    simp_rw [e]
    exact total_eq v pole
  have hself : 2 * J v v = total pole := by
    have h1 := general_moment v first
    have h2 := general_moment v second
    have h3 := general_moment v pole
    simp [dot,first,second,pole] at h1 h2 h3 hsum ⊢
    linarith only [h1,h2,h3,hsum,congrArg (· * J v v) v.unit]
  rw [← hself]
  linarith only [general_moment v u]

#print axioms mixed_moment
end
end N18.Radial
