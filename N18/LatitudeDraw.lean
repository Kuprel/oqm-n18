import N18.Compensation
import N18.Weights

/-!
# A first draw depending on latitude

Only the north-facing copy of a line has mass in this draw. With z the
absolute height, its density is the smaller of (c + 1/c) z and 1 + c z.
The second draw fills the envelope 1 ± c z.
-/
namespace N18.Radial
open MeasureTheory
open scoped Classical
noncomputable section
variable {c : ℝ}

def taper (c L Z : ℝ) := min ((c+1/c)*Z) (L+c*Z)

def slopeLaw (c : ℝ) (x : E) := taper c (lengthMass x) |charge pole x|

theorem slope_eq (hc : 0 < c) (x : E) :
    slopeLaw c x = (c+1/c)*|charge pole x| - (1/c)*twins pole c x := by
  have hl := length_nonneg x
  have h0 := mul_nonneg hc.le hl
  have aux : twins pole c x = max (|charge pole x| - c * lengthMass x) 0 := by
    have hn : charge pole.neg x = -charge pole x := by rw [charge,neg_lin,mul_neg,charge]
    rw [twins,cap,cap,hn]
    rcases le_total 0 (charge pole x) with h|h
    · rw [abs_of_nonneg h,max_eq_right (show -charge pole x - c*lengthMass x ≤ 0 by linarith),add_zero]
    · rw [abs_of_nonpos h,max_eq_right (show charge pole x - c*lengthMass x ≤ 0 by linarith),zero_add]
  rw [slopeLaw,taper,aux, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1/c),mul_zero]
  have hh : (c+1/c)*|charge pole x| - 1/c*(|charge pole x| - c*lengthMass x) =
      lengthMass x + c * |charge pole x| := by field_simp; ring
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem slope_int (c : ℝ) : Integrable (slopeLaw c) :=
  (((int_charge pole).abs.const_mul (c+1/c)).inf
    (lengthMass_int.add ((int_charge pole).abs.const_mul c)))

theorem slope_pos (hc : 0 < c) (x : E) : 0 ≤ slopeLaw c x := by
  unfold slopeLaw taper
  have := length_nonneg x
  exact le_min (by positivity) (by positivity)

theorem slope_sum (hc : 0 < c) (hc' : c < 1) :
    ∫ x, slopeLaw c x = 2 * total pole := by
  simp_rw [slope_eq hc]
  rw [integral_sub ((int_charge pole).abs.const_mul _) ((twins_int pole c).const_mul _),
    integral_const_mul,integral_const_mul,twins_sum pole hc.le hc']
  change (c+1/c)*total pole - _ = _
  field_simp
  ring

variable (d : Finset Direction)
def draw1 (c : ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (slopeLaw c) i else 0

def draw2 (c : ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then
    halfWeight d (fun x => lengthMass x + c*|charge pole x| - slopeLaw c x) i
  else halfWeight d (fun x => lengthMass x - c*|charge pole x|) i

theorem draw1_nonneg (hc : 0 < c) (i : (toProbes d).Label) : 0 ≤ draw1 d c i := by
  unfold draw1
  split
  · exact div_nonneg (weight_nonneg d _ (slope_pos hc)) (by norm_num)
  · exact le_rfl

theorem abs_charge_le (v : Direction) (x : E) : |charge v x| ≤ lengthMass x := by
  rw [charge,abs_mul,abs_of_nonneg (radial_nonneg _)]
  exact mul_le_mul_of_nonneg_left (lin_bound v x) (radial_nonneg x)

theorem draw2_nonneg (hc' : c < 1) (i : (toProbes d).Label) : 0 ≤ draw2 d c i := by
  unfold draw2
  split
  · exact div_nonneg (weight_nonneg d _ (fun x => sub_nonneg.mpr (min_le_right _ _)))
      (by norm_num)
  · exact div_nonneg (weight_nonneg d _ (fun x => sub_nonneg.mpr
      ((mul_le_of_le_one_left (abs_nonneg _) hc'.le).trans (abs_charge_le _ _)))) (by norm_num)

theorem draw1_sum (hc : 0 < c) (hc' : c < 1) : ∑ i, draw1 d c i = 1 := by
  have he (k : Pattern d) :
      ∑ a : Bool, draw1 d c (k,a) = weight d k (slopeLaw c) / 2 := by
    cases h : answer d k pole <;> simp [draw1,halfWeight,h]
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
  erw [← Finset.sum_div,weight_total d (slope_int c),slope_sum hc hc',
    mul_div_cancel_right₀ _ (total_pos pole).ne']
  norm_num

theorem draw2_sum (hc : 0 < c) (hc' : c < 1) : ∑ i, draw2 d c i = 1 := by
  have he (k : Pattern d) :
      ∑ a : Bool, (draw1 d c (k,a) + draw2 d c (k,a)) = weight d k lengthMass := by
    have hi := (int_charge pole).abs.const_mul c
    have aux : weight d k (fun x => lengthMass x + c * |charge pole x| - slopeLaw c x) =
        weight d k lengthMass + weight d k (fun x => c * |charge pole x|) - weight d k (slopeLaw c) := by
      erw [weight_sub d k (lengthMass_int.add hi) (slope_int c),weight_add d k lengthMass_int hi]
    cases h : answer d k pole <;>
      simp only [draw1,draw2,Fintype.sum_bool,halfWeight,h, Bool.true_eq_false,
        Bool.false_eq_true,↓reduceIte,
        aux,weight_sub d k lengthMass_int hi] <;> ring
  have ht : ∑ i, (draw1 d c i + draw2 d c i) = 2 := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
    erw [weight_total d lengthMass_int,meanLength,mul_div_cancel_right₀ _ (total_pos pole).ne']
  rw [Finset.sum_add_distrib,draw1_sum d hc hc'] at ht
  linarith

#print axioms draw2_sum
end
end N18.Radial
