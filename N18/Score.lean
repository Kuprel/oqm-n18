import N18.Allocation

namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def saving (p : ℝ) := (1 - bias p) * (2 + bias p) / (8 * (1 + bias p))

theorem steer_direction (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) :
    along p u (steer hp hq u a) =
      (sign a * sizeSq p u + bias p * u.z) / den p u a := by
  simp only [along,steer,sizeSq]
  field_simp [(den_pos hp hq u a).ne']
  ring

theorem score_steer (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) :
    score p u (steer hp hq u a) = (2 - 2 * bias p^2 * u.z^2) / (8 * scale p^2) := by
  rw [score,steer_direction hp hq,size_eq hp hq,scale_sq hp hq]
  congr 1
  simp only [steer]
  field_simp [(den_pos hp hq u a).ne']
  cases a <;> simp [den,sign] <;> ring

theorem score_pole (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    score p u pole =
      (3 - bias p^2 - (1 + bias p^2) * u.z^2) / (8 * scale p^2) := by
  rw [score,size_eq hp hq,scale_sq hp hq]
  simp [along,pole]
  ring

theorem saving_le (hp : 1/2 < p) (hq : p < 1) :
    2 * saving p ≤ 1 - bias p := by
  have hb := bias_pos hp
  rw [saving,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (bias_le hq))
    (show 0 ≤ 4 + 6 * bias p by linarith)]

theorem reserve_total (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    saving p ≤ (∫ x, reserve p u x) / total pole := by
  have hn := (total_pos pole).ne'
  rw [(reserve_integral hp hq u).2,mul_div_cancel_left₀ _ hn,
    score_steer hp hq,score_steer hp hq,score_pole hp hq,← add_mul,prior_add,one_mul]
  have hs := scale_sq_pos hp hq
  have hb := bias_pos hp
  have he : saving p = (1 - bias p)^2 * (2 + bias p) / (8 * scale p^2) := by
    rw [saving,div_eq_div_iff (by positivity) (by positivity)]
    rw [scale_sq hp hq]
    ring
  rw [he]
  rw [← mul_div_assoc,← sub_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hb.le (sq_nonneg (1 - bias p))) (sq_nonneg u.z)]

theorem avail_total (hp : 1/2 < p) (hq : p < 1)
    (h : 30 ≤ 41 * bias p ^ 2 + 21 * bias p) :
    (∫ x, avail p x) / total pole ≤ 1 + saving p := by
  unfold avail
  rw [integral_sub (major_int p) ((int_charge pole).abs.const_mul _)]
  unfold major
  rw [integral_div,integral_add (lengthMass_int.const_mul _) ((squareMass_int pole).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,meanLength,secondMoment]
  change (_ - bias p * total pole) / total pole ≤ _
  have ht := total_pos pole
  have hp0 : 0 < p := by linarith
  have he : 1 + bias p = 2 * p := by unfold bias; ring
  rw [saving,he,scale_sq hp hq]
  rw [div_le_iff₀ ht]
  field_simp
  unfold bias at *
  linarith only [h]

#print axioms reserve_total
#print axioms avail_total
end
end N18.Radial
