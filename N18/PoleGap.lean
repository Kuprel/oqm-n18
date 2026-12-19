import N18.HingeCost

/-!
# A pointwise gap below a sphere of radius one
-/

namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p c : ℝ}

theorem pole_gap (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    ∃ w : Direction, ∀ x : E, |amp p u x| ≤
      lengthMass x - (1-bias p^2) * (lengthMass x - |charge w x|) -
      bias p^2 / 2 * (lengthMass x - |charge pole x|) := by
  let c := bias p
  let s := scale p
  have h0 : 0 < c := bias_pos hp
  have h1 : c < 1 := by unfold c bias; linarith
  have hs : 0 ≤ s := scale_nonneg _
  have he : s^2 = 1-c^2 := scale_sq hp hq
  have hs' : 0 < s := by nlinarith
  let t := Real.sqrt (1-c^2*u.z^2)
  have hu : u.z^2 ≤ 1 := by nlinarith [u.unit,sq_nonneg u.x,sq_nonneg u.y]
  have hz : 0 ≤ c^2 * (1-u.z^2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)
  have ht' : 0 < 1-c^2*u.z^2 := by linarith [sq_pos_of_pos hs']
  have ht : 0 < t := Real.sqrt_pos.mpr ht'
  have ht2 : t^2 = 1-c^2*u.z^2 := Real.sq_sqrt ht'.le
  have ht3 : s ≤ t := by nlinarith
  have hw : (u.x/t)^2 + (-u.y/t)^2 + (s*u.z/t)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (by positivity),one_mul,
      ht2,mul_pow,neg_sq,he]
    linarith only [u.unit]
  let w : Direction := ⟨u.x/t,-u.y/t,s*u.z/t,hw⟩
  refine ⟨w,fun x => ?_⟩
  have hA : amp p u x = s*t*charge w x + c^2*u.z*charge pole x := by
    rw [linear_charge w,amp]
    change s * _ + _ = _
    simp only [w]
    field_simp
    linarith only [congrArg (· * (u.z * charge pole x)) he]
  have hl := length_nonneg x
  have ha : s^2 ≤ s*t := by nlinarith
  have hb : 2*(s*t-s^2) ≤ c^2*(1-u.z^2) := by nlinarith [sq_nonneg (s-t)]
  have hh : (1-u.z^2)*lengthMass x + 2*|u.z| * |charge pole x| ≤
      lengthMass x + |charge pole x| := by
    have h := mul_nonneg (sq_nonneg (|u.z|-1)) (abs_nonneg (charge pole x))
    rw [sub_sq,sq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_left (abs_charge_le pole x) (sq_nonneg u.z)]
  have hT := abs_add_le (s*t*charge w x) (c^2*u.z*charge pole x)
  rw [← hA,abs_mul (s*t),abs_of_pos (mul_pos hs' ht),abs_mul (c^2*u.z),
    abs_mul (c^2),abs_of_nonneg (sq_nonneg c)] at hT
  change |amp p u x| ≤ lengthMass x - (1-c^2) * (lengthMass x - |charge w x|) -
      c^2 / 2 * (lengthMass x - |charge pole x|)
  rw [← he]
  linarith only [hT, mul_le_mul_of_nonneg_right hb hl,
    mul_le_mul_of_nonneg_left (abs_charge_le w x) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hh (sq_nonneg c),congrArg (· * lengthMass x) he]

#print axioms pole_gap
end
end N18.Radial
