import N18.Second
import N18.Envelope

/-!
# A quadratic majorant for a stretched projection

The transverse coordinates have contraction factor scale p. A bound by
a radial term and a quadratic height term gives a short expression for
the total envelope mass.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def amp (p : ℝ) (u : Direction) (x : E) :=
  scale p * (u.x * charge first x - u.y * charge second x) + u.z * charge pole x

def major (p : ℝ) (x : E) :=
  ((p^2 + scale p ^ 2) * lengthMass x + bias p ^ 2 * squareMass pole x) / (2 * p)

theorem amp_int (p : ℝ) (u : Direction) : Integrable (amp p u) :=
  ((((int_charge first).const_mul u.x).sub
     ((int_charge second).const_mul u.y)).const_mul (scale p)).add
     ((int_charge pole).const_mul u.z)

theorem major_int (p : ℝ) : Integrable (major p) :=
  ((lengthMass_int.const_mul _).add ((squareMass_int pole).const_mul _)).div_const _

theorem scalar_bound (u : Direction) (s t a b z : ℝ) :
    2 * t * (s * (u.x*a - u.y*b) + u.z*z) ≤ t^2 + s^2*(a^2+b^2) + z^2 := by
  have hu := congrArg (t^2 * ·) u.unit
  linarith only [hu,sq_nonneg (t*u.x-s*a),sq_nonneg (t*u.y+s*b),sq_nonneg (t*u.z-z)]

theorem amp_le (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    amp p u x ≤ major p x := by
  by_cases h : x = 0
  · simp [h,amp,major,lengthMass,squareMass,charge,lin]
  have hr := norm_pos_iff.mpr h
  have hp0 : 0 < p := by linarith
  have hs := scalar_bound u (scale p) (p*‖x‖) (lin first x) (lin second x) (lin pole x)
  have he : scale p ^ 2 * (lin first x ^ 2 + lin second x ^ 2) + lin pole x ^ 2 =
      scale p ^ 2 * ‖x‖^2 + bias p ^ 2 * lin pole x ^ 2 := by
    rw [← lin_square,scale_sq hp hq]
    ring
  rw [add_assoc,he] at hs
  unfold amp major lengthMass charge squareMass
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul _ (bias p ^ 2 * _) ‖x‖,mul_assoc (bias p ^ 2) _ ‖x‖,div_mul_cancel₀ _ hr.ne']
  linarith only [mul_le_mul_of_nonneg_left hs (radial_nonneg x)]

theorem major_bound (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    |amp p u x| ≤ major p x := by
  rw [abs_le]
  refine ⟨?_,amp_le hp hq u x⟩
  have hn := amp_le hp hq u.neg x
  simp only [amp,Direction.neg] at hn
  unfold amp
  linarith

theorem major_sum (hp : 1/2 < p) (hq : p < 1) (h : 8*p + 1 ≤ 11*p^2) :
    (∫ x, major p x) / total pole ≤ 1 + bias p := by
  unfold major
  rw [integral_div,integral_add (lengthMass_int.const_mul _)
    ((squareMass_int pole).const_mul _),integral_const_mul,integral_const_mul,
    meanLength,secondMoment,scale_sq hp hq]
  have ht := total_pos pole
  rw [div_le_iff₀ ht,div_le_iff₀ (by linarith)]
  unfold bias
  linarith only [mul_le_mul_of_nonneg_right h ht.le]

#print axioms major_sum
#print axioms major_bound
end
end N18.Radial
