import N18.Bilinear

/-!
# Projection defect

For a fixed input u the correlation vector has length at most one.
The quadratic defect records how far a given projection is from reaching
its largest value over all inputs.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

def signal (p : ℝ) (u : Direction) (x : E) :=
  scale p * (u.x * lin first x - u.y * lin second x) + u.z * lin pole x

def sizeSq (p : ℝ) (u : Direction) := scale p ^ 2 * (u.x^2+u.y^2) + u.z^2
def along (p : ℝ) (u v : Direction) :=
  scale p * (u.x * v.x - u.y * v.y) + u.z * v.z

theorem size_eq (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    sizeSq p u = scale p ^ 2 + bias p ^ 2 * u.z^2 := by
  unfold sizeSq
  rw [scale_sq hp hq]
  linear_combination (1-bias p^2) * u.unit

theorem scale_sq_pos (hp : 1/2 < p) (hq : p < 1) : 0 < scale p^2 := by
  rw [scale_sq hp hq]
  have h1 : bias p < 1 := by unfold bias; linarith
  nlinarith [bias_pos hp]

theorem normalize_along (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    ∃ (w : Direction) (k : ℝ), k^2 = sizeSq p u ∧
      (∀ x, signal p u x = k * lin w x) ∧ ∀ v, along p u v = k * dot w v := by
  have hs : 0 < sizeSq p u := by
    rw [size_eq hp hq]
    exact add_pos_of_pos_of_nonneg (scale_sq_pos hp hq) (by positivity)
  let k := Real.sqrt (sizeSq p u)
  have hk : k^2 = sizeSq p u := Real.sq_sqrt hs.le
  have hn : k ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hh : (scale p*u.x/k)^2 + (-scale p*u.y/k)^2 + (u.z/k)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (pow_ne_zero _ hn),one_mul,hk]
    unfold sizeSq
    ring
  let w : Direction := ⟨scale p*u.x/k,-scale p*u.y/k,u.z/k,hh⟩
  refine ⟨w,k,hk,?_,?_⟩
  · intro x
    simp [signal,lin,w,first,second,pole,vec,PiLp.inner_apply,Fin.sum_univ_succ]
    field_simp
    ring
  · intro v
    simp only [along,w,dot]
    field_simp
    ring

def height (x : E) := lin pole x / ‖x‖
def reading (p : ℝ) (u : Direction) (x : E) := signal p u x / ‖x‖
def capSq (p : ℝ) (x : E) := scale p^2 + bias p^2 * height x ^ 2

theorem height_bound (x : E) : |height x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,height]
  rw [height,abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hx)]
  exact lin_bound pole x

theorem cap_le_one (hp : 1/2 < p) (hq : p < 1) (x : E) : capSq p x ≤ 1 := by
  have he : height x ^ 2 ≤ 1 := by
    nlinarith [height_bound x,abs_nonneg (height x),sq_abs (height x)]
  rw [capSq,scale_sq hp hq]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (bias p))]

theorem signal_bound (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    reading p u x ^ 2 ≤ capSq p x := by
  by_cases hx : x = 0
  · simp [hx,reading,capSq,height,sq_nonneg]
  have hr := norm_pos_iff.mpr hx
  have hs := scalar_bound u (scale p) (signal p u x) (lin first x) (lin second x) (lin pole x)
  have he : scale p ^ 2 * (lin first x ^ 2 + lin second x ^ 2) + lin pole x ^ 2 =
      scale p ^ 2 * ‖x‖^2 + bias p ^ 2 * lin pole x ^ 2 := by
    rw [← lin_square,scale_sq hp hq]
    ring
  rw [add_assoc,he] at hs
  rw [reading,capSq,height,div_pow,div_pow,← mul_div_assoc]
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  unfold signal at *
  linarith only [hs]

theorem amp_eq (p : ℝ) (u : Direction) (x : E) :
    amp p u x = lengthMass x * reading p u x := by
  by_cases hx : x = 0
  · simp [hx,amp,charge,lin,lengthMass]
  unfold amp reading signal charge lengthMass
  field_simp [(norm_pos_iff.mpr hx).ne']

theorem pole_eq (x : E) : charge pole x = lengthMass x * height x := by
  simpa [amp,pole,reading,signal,height] using amp_eq 0 pole x

theorem length_nonneg (x : E) : 0 ≤ lengthMass x :=
  mul_nonneg (radial_nonneg _) (norm_nonneg _)

theorem major_eq (p : ℝ) (x : E) :
    major p x = lengthMass x * ((p^2+capSq p x)/(2*p)) := by
  by_cases hx : x = 0
  · simp [hx,major,squareMass,lengthMass]
  have he : squareMass pole x = lengthMass x * height x ^ 2 := by
    unfold squareMass lengthMass height
    field_simp [(norm_pos_iff.mpr hx).ne']
  rw [major,he,capSq]
  ring

#print axioms normalize_along
#print axioms signal_bound
end
end N18.Radial
