import N18.Defect

/-!
# A common lower bound for the remainder and the unused part of its envelope
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def remainder (p : ℝ) (u : Direction) (x : E) :=
  max (|amp p u x| - bias p * |charge pole x|) 0
def avail (p : ℝ) (x : E) := major p x - bias p * |charge pole x|
def defect (p : ℝ) (u : Direction) (x : E) :=
  (capSq p x - reading p u x ^ 2) / (2 * scale p ^ 2)
def reserve (p : ℝ) (u : Direction) (x : E) :=
  remainder p u x * defect p u x

theorem remainder_int (p : ℝ) (u : Direction) : Integrable (remainder p u) :=
  ((amp_int p u).abs.sub ((int_charge pole).abs.const_mul _)).pos_part

theorem avail_int (p : ℝ) : Integrable (avail p) :=
  (major_int p).sub ((int_charge pole).abs.const_mul _)

theorem defect_nonneg (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    0 ≤ defect p u x :=
  div_nonneg (sub_nonneg.mpr (signal_bound hp hq u x)) (by positivity)

theorem defect_le (hp : 1/2 < p) (hq : p < 1) (hs : 1 ≤ 2 * scale p ^ 2)
    (u : Direction) (x : E) : defect p u x ≤ 1 := by
  rw [defect,div_le_one (by linarith)]
  linarith [cap_le_one hp hq x,sq_nonneg (reading p u x)]

theorem reserve_le (hp : 1/2 < p) (hq : p < 1) (hs : 1 ≤ 2 * scale p ^ 2)
    (u : Direction) (x : E) : reserve p u x ≤ remainder p u x :=
  mul_le_of_le_one_right (le_max_right _ _) (defect_le hp hq hs u x)

theorem reserve_nonneg (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    0 ≤ reserve p u x :=
  mul_nonneg (le_max_right _ _) (defect_nonneg hp hq u x)

theorem common_aux {w b r k : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hkw : w ≤ k) (hr : 0 < r) (he : k^2 = r + b^2) :
    max (w-b) 0 * ((k^2 - w^2)/(2*r)) ≤ k - b - max (w-b) 0 := by
  have hk := hw.trans hkw
  rcases le_total b w with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh : (k+w) * (w-b) ≤ 2*r := by
      calc
        _ ≤ (2*k)*(k-b) := mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        _ ≤ _ := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hkw)]
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,sub_zero]
    nlinarith

theorem reserve_room (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    reserve p u x ≤ avail p x - remainder p u x := by
  let k := Real.sqrt (capSq p x)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have he : k^2 = capSq p x :=
    Real.sq_sqrt ((sq_nonneg _).trans (signal_bound hp hq u x))
  have hw : |reading p u x| ≤ k := by nlinarith [signal_bound hp hq u x,sq_abs (reading p u x)]
  have hp' : 0 < p := by linarith
  have hmajor : k ≤ (p^2 + capSq p x) / (2*p) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k-p)]
  have hb := mul_nonneg (bias_pos hp).le (abs_nonneg (height x))
  have aux := common_aux (abs_nonneg _) hb hw (scale_sq_pos hp hq)
    (show k ^ 2 = scale p ^ 2 + (bias p * |height x|)^2 by
      rw [he,capSq,mul_pow,sq_abs])
  rw [he,sq_abs] at aux
  have hi := mul_le_mul_of_nonneg_left
    (aux.trans (sub_le_sub (sub_le_sub hmajor le_rfl) le_rfl)) (length_nonneg x)
  unfold reserve avail remainder defect
  rw [amp_eq,pole_eq,major_eq,abs_mul,abs_mul,abs_of_nonneg (length_nonneg x)]
  have hm : max (lengthMass x * |reading p u x| -
      bias p * (lengthMass x * |height x|)) 0 =
      lengthMass x * max (|reading p u x| - bias p * |height x|) 0 := by
    rw [mul_max_of_nonneg _ _ (length_nonneg x),mul_zero,mul_sub,mul_left_comm (lengthMass x) (bias p)]
  rw [hm]
  linarith only [hi]

#print axioms reserve_room
end
end N18.Radial
