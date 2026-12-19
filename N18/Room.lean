import N18.SharedBound

/-!
# Unused mass in a quadratic envelope

A unit vector w associated with Alice's input controls the gap measured
from the upper bound on her response. Two opposite caps around w will
bound the loss when the gap is small.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def quad (p : ℝ) (x : E) :=
  ((81/100 + scale p^2) * lengthMass x + bias p^2 * squareMass pole x) / (9/5)

def room (p : ℝ) (x : E) := quad p x - bias p * |charge pole x|

theorem quad_int (p : ℝ) : Integrable (quad p) :=
  ((lengthMass_int.const_mul _).add ((squareMass_int pole).const_mul _)).div_const _

theorem room_int (p : ℝ) : Integrable (room p) :=
  (quad_int p).sub ((int_charge pole).abs.const_mul _)

theorem quad_eq (p : ℝ) (x : E) :
    quad p x = lengthMass x * ((81/100+capSq p x)/(9/5)) := by
  by_cases hx : x = 0
  · simp [hx,quad,squareMass,lengthMass]
  have he : squareMass pole x = lengthMass x * height x ^ 2 := by
    unfold squareMass lengthMass height
    field_simp [(norm_pos_iff.mpr hx).ne']
  rw [quad,he,capSq]
  ring

theorem room_pos (p : ℝ) (x : E) : 0 ≤ room p x := by
  rw [room,quad_eq,pole_eq,abs_mul,abs_of_nonneg (length_nonneg _),mul_left_comm,
    ← mul_sub,capSq]
  apply mul_nonneg (length_nonneg _)
  have hs := sq_nonneg (bias p * |height x| - 9/10)
  linarith only [hs,sq_nonneg (scale p),congrArg (bias p ^ 2 * ·) (sq_abs (height x))]

theorem room_envelope (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    remainder p u x ≤ room p x := by
  unfold room remainder
  refine max_le (sub_le_sub ?_ le_rfl) (room_pos p x)
  change |amp p u x| ≤ quad p x
  rw [amp_eq,abs_mul,abs_of_nonneg (length_nonneg _),quad_eq]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg _)
  linarith only [signal_bound hp hq u x,sq_nonneg (|reading p u x| - 9/10),sq_abs (reading p u x)]

theorem gap_direction (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    {t : ℝ} (ht : 0 < t) (he : t^2 = 1-offset p u^2) :
    ∃ w : Direction, ∀ x : E, scale p * t * (lengthMass x - |charge w x|) ≤
      quad p x - |amp p u x| := by
  have he' : t^2 = 1-bias p^2 * u.z^2 := by
    rw [he,offset,mul_pow,sq_abs]
  have hu : (u.x/t)^2 + (-u.y/t)^2 + (scale p*u.z/t)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (by positivity),one_mul,
      he',mul_pow,neg_sq,scale_sq hp hq]
    linarith only [u.unit]
  let w : Direction := ⟨u.x/t,-u.y/t,scale p*u.z/t,hu⟩
  refine ⟨w,fun x => ?_⟩
  have h1 : amp p u x = scale p*t*charge w x + bias p^2*u.z*charge pole x := by
    rw [linear_charge w,amp]
    simp only [w]
    field_simp
    linarith only [congrArg (· * (u.z * charge pole x)) (scale_sq hp hq)]
  have h2 : scale p*t*lengthMass x + |bias p^2*u.z*charge pole x| ≤ quad p x := by
    rw [quad_eq,pole_eq,abs_mul,abs_mul,abs_mul,abs_of_nonneg (length_nonneg _),
      abs_of_nonneg (sq_nonneg (bias p))]
    have hs : scale p*t + bias p^2*|u.z| * |height x| ≤
        (81/100+capSq p x)/(9/5) := by
      unfold capSq
      linarith only [sq_nonneg (scale p-9/10*t),
        sq_nonneg (bias p * (|height x| - 9/10*|u.z|)),he',
        congrArg (bias p ^ 2 * ·) (sq_abs (height x)),
        congrArg (bias p ^ 2 * ·) (sq_abs u.z)]
    linarith only [mul_le_mul_of_nonneg_left hs (length_nonneg x)]
  rw [h1]
  have hh := abs_add_le (scale p*t*charge w x) (bias p^2*u.z*charge pole x)
  rw [abs_mul (scale p*t),abs_of_nonneg (mul_nonneg (scale_nonneg p) ht.le)] at hh
  linarith only [hh,h2]

#print axioms room_envelope
#print axioms gap_direction
end
end N18.Radial
