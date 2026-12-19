import N18.Score

/-!
# Allocating the unused mass on finite sign cells
-/
namespace N18.Radial
open MeasureTheory Set
open scoped Classical
noncomputable section

variable {p : ℝ} (d : Finset Direction)
theorem weight_sub (k : Pattern d) {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) :
    weight d k (fun x => f x - g x) = weight d k f - weight d k g := by
  have e (x) : (cell d k).indicator (fun x => f x - g x) x =
      (cell d k).indicator f x - (cell d k).indicator g x := by
    by_cases h : x ∈ cell d k <;> simp [h]
  unfold weight
  simp_rw [e]
  rw [integral_sub (hf.indicator (cell_meas d k)) (hg.indicator (cell_meas d k)),sub_div]

theorem weight_nonneg (k : Pattern d) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ weight d k f := by
  apply div_nonneg _ (total_pos _).le
  exact integral_nonneg fun _ => indicator_nonneg (fun x _ => hf x) _

theorem weight_abs (k : Pattern d) (v : Direction) (hv : v ∈ d) :
    weight d k (fun x => |charge v x|) = |(toProbes d).L k v| := by
  change _ = |coeff d k v|
  rw [project_self d k v hv,project_eq d k v v hv]
  unfold weight product
  simp_rw [charge_abs]

theorem weight_remainder (hp : 1/2 < p) (hq : p < 1) (k : Pattern d) (u : Direction)
    (hz : pole ∈ d) (hu : ∀ a, steer hp hq u a ∈ d) :
    weight d k (remainder p u) =
      max (|(toProbes d).axial p u k| - bias p * |(toProbes d).L k pole|) 0 := by
  let v := steer hp hq u
  have hi (a : Bool) : Integrable (fun x => prior p u a * |charge (v a) x|) :=
    (int_charge (v a)).abs.const_mul _
  have his : Integrable (fun x => prior p u true * |charge (v true) x| +
      prior p u false * |charge (v false) x|) := (hi true).add (hi false)
  have he (a : Bool) :
      prior p u a * |(toProbes d).L k (v a)| =
      |bias p * (toProbes d).L k pole + sign a * (toProbes d).axial p u k| / 2 := by
    have hp0 : 0 ≤ prior p u a := div_nonneg (den_pos hp hq _ _).le (by norm_num)
    have he' : prior p u a * (toProbes d).L k (v a) =
        (bias p * (toProbes d).L k pole + sign a * (toProbes d).axial p u k)/2 := by
      rw [(toProbes d).linear k (v a)]
      simp only [v,prior,steer,Probes.axial]
      field_simp [(den_pos hp hq u a).ne']
      ring
    rw [← abs_of_nonneg hp0,← abs_mul,he',abs_div]
    norm_num
  rw [funext (remainder_eq hp hq u)]
  rw [weight_sub d k his ((int_charge pole).abs.const_mul _),weight_add d k (hi true) (hi false),
    weight_mul,weight_mul,weight_mul,weight_abs d k _ (hu true),weight_abs d k _ (hu false),
    weight_abs d k _ hz,he,he]
  have e (a b : ℝ) : |a+b|/2 + |a-b|/2 - |a| = max (|b| - |a|) 0 := by
    simp only [max_def,abs_eq_max_neg]
    split_ifs <;> linarith
  have hh : |bias p * (toProbes d).L k pole| = bias p * |(toProbes d).L k pole| := by
    rw [abs_mul,abs_of_pos (bias_pos hp)]
  simpa only [hh,sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_mul,
    sub_eq_add_neg] using e (bias p * (toProbes d).L k pole) ((toProbes d).axial p u k)

def halfWeight (f : E → ℝ) (i : (toProbes d).Label) := weight d i.1 f / 2

theorem halfWeight_sum {f : E → ℝ} (hf : Integrable f) :
    ∑ i, halfWeight d f i = (∫ x, f x) / total pole := by
  rw [Fintype.sum_prod_type,← weight_total d hf]
  apply Finset.sum_congr rfl
  intro k _
  simp only [halfWeight,Fintype.sum_bool]
  ring

#print axioms weight_remainder
end
end N18.Radial
