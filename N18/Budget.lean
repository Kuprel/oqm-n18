import N18.Cubic

/-!
# Integrating the improved common mass
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def budget (p : ℝ) := (1-bias p) * (14 + 5*bias p) / (36 * (1 + bias p))

theorem budget_pos (hp : 1/2 < p) (hq : p < 1) : 0 ≤ budget p := by
  have hb := bias_pos hp
  have := sub_nonneg.mpr (bias_le hq)
  unfold budget
  positivity

theorem budget_le (hp : 1/2 < p) (hq : p < 1) :
    2 * budget p ≤ 1 - bias p := by
  have hb := bias_pos hp
  rw [budget,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (bias_le hq))
    (show 0 ≤ 8 + 26 * bias p by linarith)]

theorem remainder_total (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    ∫ x, remainder p u x = (1 - bias p) * total pole := by
  let v := steer hp hq u
  have hi (a : Bool) : Integrable (fun x => prior p u a * |charge (v a) x|) :=
    (int_charge (v a)).abs.const_mul _
  have his : Integrable (fun x => prior p u true * |charge (v true) x| +
      prior p u false * |charge (v false) x|) := (hi true).add (hi false)
  rw [funext (remainder_eq hp hq u),integral_sub his ((int_charge pole).abs.const_mul _),
    integral_add (hi true) (hi false),integral_const_mul,integral_const_mul,integral_const_mul]
  change prior p u true * total (v true) + prior p u false * total (v false) -
    bias p * total pole = _
  rw [total_eq (v true) pole,total_eq (v false) pole,← add_mul,prior_add,sub_mul]

theorem margin_total (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    budget p ≤ (∫ x, margin p u x) / total pole := by
  have hb := bias_pos hp
  have he : budget p = 2 * saving p - (1-bias p)/9 := by
    rw [budget,saving]
    field_simp
    ring
  have hs := reserve_total hp hq u
  have ht := total_pos pole
  rw [le_div_iff₀ ht] at hs
  have hh := integral_mono
    (((reserve_integral hp hq u).1.const_mul 2).sub ((remainder_int p u).div_const 9))
    (margin_int hp hq u) (fun _ => le_max_left _ _)
  change (∫ x, 2 * reserve p u x - remainder p u x / 9) ≤ ∫ x, margin p u x at hh
  rw [integral_sub ((reserve_integral hp hq u).1.const_mul _)
    ((remainder_int p u).div_const _),integral_const_mul,integral_div,remainder_total hp hq] at hh
  rw [he,le_div_iff₀ ht]
  linarith only [hh,hs]

theorem budget_bound (hp : 1/2 < p) (hq : p < 1)
    (h : 40 ≤ 61 * bias p ^ 2 + 27 * bias p) :
    (∫ x, avail p x) / total pole ≤ 1 + budget p := by
  unfold avail
  rw [integral_sub (major_int p) ((int_charge pole).abs.const_mul _)]
  unfold major
  rw [integral_div,integral_add (lengthMass_int.const_mul _) ((squareMass_int pole).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,meanLength,secondMoment]
  change (_ - bias p * total pole) / total pole ≤ _
  have ht := total_pos pole
  have hp0 : 0 < p := by linarith
  have he : 1 + bias p = 2 * p := by unfold bias; ring
  rw [budget,he,scale_sq hp hq]
  rw [div_le_iff₀ ht]
  field_simp
  unfold bias at *
  linarith only [h]

#print axioms margin_total
#print axioms budget_bound
end
end N18.Radial
