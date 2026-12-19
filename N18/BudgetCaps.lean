import N18.Compensation
import N18.Weights

/-!
# Making the second proposal nonnegative

Near a pole the nominal deduction for the first proposal can exceed the
remaining mass. Returning a small cap to the affected sign pays for this
and still leaves total mass at most one.
-/
namespace N18.Radial
open MeasureTheory
open scoped Classical
noncomputable section
variable {p c : ℝ}

theorem deduction_le (h : 1/2 ≤ c) (h' : c ≤ 31/50)
    {z : ℝ} (hz : 0 ≤ z) (_hz' : z ≤ 1) :
    (2*rate c+c)*z - ((81/100+(1-c^2+c^2*z^2))/(9/5)) ≤ max (z-47/60) 0 := by
  unfold rate
  by_cases he : z ≤ 3/5
  · apply le_trans _ (le_max_right _ _)
    linarith only [sq_nonneg (c*z),mul_le_mul_of_nonneg_right h hz,he,
      show c^2 ≤ (31/50)^2 by nlinarith]
  have hu : c^2 - (1/2)^2 ≤ (9/8)*(c-1/2) := by
    nlinarith only [mul_nonneg (show 0 ≤ c-1/2 by linarith)
      (show 0 ≤ 5/8-c by linarith)]
  have hv : 0 ≤ c^2 - (1/2)^2 := by nlinarith
  linarith only [mul_nonneg hv (sq_nonneg z),hu,h,
    mul_nonneg (show 0 ≤ c-1/2 by linarith) (show 0 ≤ z-3/5 by linarith),
    sq_nonneg (z-1),le_max_left (z-47/60) 0,le_max_right (z-47/60) 0]

theorem deduction_bound (hp : 1/2 < p) (hq : p < 1)
    (h : 1/2 ≤ bias p) (h' : bias p ≤ 31/50) (x : E) :
    2 * rate (bias p) * |charge pole x| ≤ room p x + twins pole (47/60) x := by
  have hb := deduction_le h h' (abs_nonneg (height x)) (height_bound x)
  rw [sq_abs,← scale_sq hp hq] at hb
  have he : lengthMass x * max (|height x| - 47/60) 0 ≤ twins pole (47/60) x := by
    rw [mul_max_of_nonneg _ _ (length_nonneg _),mul_zero]
    refine max_le ?_ (twins_pos _ _ _)
    have hh := twins_bound pole (47/60) x
    rw [pole_eq,abs_mul,abs_of_nonneg (length_nonneg _)] at hh
    linarith only [hh]
  rw [room,quad_eq,capSq,pole_eq,abs_mul,abs_of_nonneg (length_nonneg _)]
  linarith only [he,mul_le_mul_of_nonneg_left hb (length_nonneg x)]

theorem total_budget (hp : 1/2 < p) (hq : p < 1) (h : 1/2 ≤ bias p) :
    (∫ x, room p x)/total pole + (∫ x, twins pole (47/60) x)/total pole/2 -
      rate (bias p) ≤ 1 := by
  have ht := total_pos pole
  rw [twins_sum pole (by norm_num) (by norm_num),mul_div_cancel_right₀ _ ht.ne']
  unfold room
  rw [integral_sub (quad_int p) ((int_charge pole).abs.const_mul _)]
  unfold quad
  rw [integral_div,integral_add (lengthMass_int.const_mul _) ((squareMass_int pole).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,meanLength,secondMoment]
  change (_ - bias p * total pole) / total pole + _ - _ ≤ _
  rw [scale_sq hp hq,rate]
  field_simp
  linarith only [h,sq_nonneg (bias p-1/2)]

variable (d : Finset Direction)

def refund (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (twins pole (47/60)) i else 0

theorem refund_total :
    ∑ i, refund d i = (∫ x, twins pole (47/60) x)/total pole/2 := by
  rw [Fintype.sum_prod_type,← weight_total d (twins_int pole _),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  cases h : answer d k pole <;> simp [refund,halfWeight,h]

def secondary (p : ℝ) (i : (toProbes d).Label) :=
  halfWeight d (room p) i + refund d i - rate (bias p) * (toProbes d).density pole i

theorem secondary_pos (hp : 1/2 < p) (hq : p < 1) (h : 1/2 ≤ bias p) (h' : bias p ≤ 31/50)
    (hz : pole ∈ d) (i : (toProbes d).Label) : 0 ≤ secondary d p i := by
  have hh : |(toProbes d).L i.1 pole| = (toProbes d).L i.1 pole * sign (answer d i.1 pole) :=
    project_self d i.1 pole hz
  unfold secondary refund
  split
  · rename_i he
    have hx : (toProbes d).density pole i = |(toProbes d).L i.1 pole| := by
      rw [Probes.density,he,mul_comm,← hh,max_eq_left (abs_nonneg _)]
    have hw := weight_le d i.1 ((int_charge pole).abs.const_mul _)
      ((room_int p).add (twins_int pole _)) (deduction_bound hp hq h h')
    change weight d i.1 (fun x => 2 * rate (bias p) * |charge pole x|) ≤
      weight d i.1 (fun x => room p x + twins pole (47/60) x) at hw
    erw [weight_mul,weight_abs d i.1 _ hz,weight_add d i.1 (room_int _) (twins_int _ _)] at hw
    rw [hx]
    unfold halfWeight
    linarith only [hw]
  · rename_i he
    have hs : sign i.2 = -sign (answer d i.1 pole) := by
      cases h1 : i.2 <;> cases h2 : answer d i.1 pole <;> simp [h1,h2,sign] at he ⊢
    have hx : (toProbes d).density pole i = 0 := by
      rw [Probes.density,hs,neg_mul,mul_comm,← hh,max_eq_right (neg_nonpos.mpr (abs_nonneg _))]
    rw [hx,mul_zero,sub_zero,add_zero]
    exact div_nonneg (weight_nonneg d _ (room_pos p)) (by norm_num)

theorem secondary_sum (hp : 1/2 < p) (hq : p < 1) (h : 1/2 ≤ bias p)
    (hz : pole ∈ d) : ∑ i, secondary d p i ≤ 1 := by
  unfold secondary
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    (toProbes d).unit pole hz,mul_one,halfWeight_sum d (room_int _),refund_total]
  exact total_budget hp hq h

#print axioms secondary_pos
#print axioms secondary_sum
end
end N18.Radial
