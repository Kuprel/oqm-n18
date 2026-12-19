import N18.Steering
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FunProp

/-!
# A sign integral in dimension three

A radial cutoff lets us integrate over ordinary Euclidean volume. All
normalizing constants cancel. Reflection in the line spanned by the
receiving direction leaves its sign unchanged and reverses both transverse
components.
-/
namespace N18.Radial
open MeasureTheory Set Metric
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
def vec (u : Direction) : E := !₂[u.x,u.y,u.z]

theorem vec_inner (u v : Direction) : ⟪vec u, vec v⟫_ℝ = dot u v := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_succ,dot]
  ring

theorem vec_norm (u : Direction) : ‖vec u‖ = 1 := by
  have e : ‖vec u‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,vec_inner,dot_self]
  nlinarith [norm_nonneg (vec u)]

def radial (x : E) := max (2 - ‖x‖) 0
def lin (u : Direction) (x : E) := ⟪vec u, x⟫_ℝ
def charge (u : Direction) (x : E) := radial x * lin u x

theorem radial_nonneg (x : E) : 0 ≤ radial x := le_max_right _ _

theorem compact_radial : HasCompactSupport radial := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:E) 2) ?_
  intro x hx
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
  exact max_eq_right (sub_nonpos.mpr hx.le)

theorem continuous_lin (u : Direction) : Continuous (lin u) := by unfold lin; fun_prop

theorem cont_charge (u : Direction) : Continuous (charge u) := by
  unfold charge radial lin
  fun_prop

theorem int_charge (u : Direction) : Integrable (charge u) :=
  (cont_charge u).integrable_of_hasCompactSupport
    (compact_radial.mul_right (f' := lin u))

def total (u : Direction) := ∫ x, |charge u x|

theorem total_pos (u : Direction) : 0 < total u := by
  have h : |charge u (vec u)| ≠ 0 := by
    norm_num [charge,lin,vec_inner,dot_self,radial,vec_norm]
  exact integral_pos_of_integrable_nonneg_nonzero
    (cont_charge u).abs (int_charge u).abs (fun _ => abs_nonneg _) h

theorem change_var (L : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) :
    ∫ x, f (L x) = ∫ x, f x :=
  L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding f

theorem total_eq (u v : Direction) : total u = total v := by
  let L := (ℝ ∙ (vec u - vec v))ᗮ.reflection
  have he : L (vec u) = vec v := Submodule.reflection_sub ((vec_norm u).trans (vec_norm v).symm)
  unfold total
  rw [← change_var L (fun x => |charge v x|)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [charge,radial,lin,L.norm_map,← he,L.inner_map_map]

def side (u : Direction) (x : E) := decide (0 ≤ lin u x)

theorem side_meas (u : Direction) : Measurable (side u) := by
  let S := {x | 0 ≤ lin u x}
  have hs : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_lin u).measurable
  have he : side u = S.piecewise (fun _ => true) (fun _ => false) := by
    funext x
    by_cases hx : 0 ≤ lin u x <;> simp [side,S,hx,Set.piecewise]
  rw [he]
  exact Measurable.piecewise hs measurable_const measurable_const

theorem sign_abs (v : Direction) (x : E) :
    lin v x * sign (side v x) = |lin v x| := by
  rcases le_or_gt 0 (lin v x) with h|h
  · simp [side,sign,h,abs_of_nonneg h]
  · simp [side,sign,h.not_ge,abs_of_neg h]

theorem charge_abs (v : Direction) (x : E) :
    charge v x * sign (side v x) = |charge v x| := by
  rw [charge,mul_assoc,sign_abs,abs_mul,abs_of_nonneg (radial_nonneg _)]

def product (u v : Direction) (x : E) := charge u x * sign (side v x)

theorem int_product (u v : Direction) : Integrable (product u v) := by
  have hs : Measurable (sign ∘ side v) :=
    (measurable_of_finite sign).comp (side_meas v)
  apply (int_charge u).abs.mono' ((cont_charge u).measurable.mul hs).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖product u v x‖ ≤ |charge u x|
  unfold product
  simp only [Real.norm_eq_abs,abs_mul]
  cases side v x <;> simp [sign]

theorem reflect_lin (v u : Direction) (x : E) :
    lin u ((ℝ ∙ vec v).reflection x) =
    2 * lin v x * dot u v - lin u x := by
  unfold lin
  rw [Submodule.reflection_singleton_apply,inner_sub_right,two_smul ℕ,inner_add_right,
    inner_smul_right,vec_inner,vec_norm]
  norm_num
  ring

theorem product_eq (u v : Direction) :
    ∫ x, product u v x = total v * dot u v := by
  let L := (ℝ ∙ vec v).reflection
  have h (x : E) : lin v (L x) = lin v x := by
    rw [show L = (ℝ ∙ vec v).reflection from rfl, reflect_lin,dot_self]
    ring
  have e : (fun x => product u v (L x)) =
      fun x => |charge v x| * (2 * dot u v) - product u v x := by
    funext x
    have hs : side v (L x) = side v x := by simp only [side,h]
    rw [← charge_abs v x]
    simp only [product,hs,charge]
    rw [show radial (L x) = radial x by simp only [radial,L.norm_map],
        show lin u (L x) = _ from reflect_lin v u x]
    ring
  have hi := change_var L (product u v)
  rw [e,integral_sub ((int_charge v).abs.mul_const _) (int_product u v),
    integral_mul_const] at hi
  unfold total
  linarith

#print axioms product_eq
end
end N18.Radial
