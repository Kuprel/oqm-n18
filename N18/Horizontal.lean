import N18.LatitudeMesh
import N18.HingeCost
import N18.DoubleBound
import N18.OrbitNodes

/-!
# Rotating the sampling problem around the pole
-/

namespace N18.Radial
open MeasureTheory Real Quadrature
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def azAxis (t : ℝ) : Direction :=
  ⟨cos (t/2),sin (t/2),0,by linarith only [sin_sq_add_cos_sq (t/2)]⟩

def turn (t : ℝ) := (ℝ ∙ vec (azAxis t)).reflection

def flatten (u : Direction) (x : E) := u.x * charge first x - u.y * charge second x

theorem turn_pole (t : ℝ) (x : E) : charge pole (turn t x) = -charge pole x := by
  change charge pole ((ℝ ∙ vec (azAxis t)).reflection x) = _
  simp [charge,reflect_lin,azAxis,radial,dot,pole]

theorem turn_flatten (u : Direction) (x : E) (t : ℝ) :
    flatten u (turn t x) =
      (u.x * charge first x + u.y * charge second x)*cos t +
      (u.x * charge second x - u.y * charge first x)*sin t := by
  have hx (a : Direction) : charge a (turn t x) =
      2 * charge (azAxis t) x * dot a (azAxis t) - charge a x := by
    change charge a ((ℝ ∙ vec (azAxis t)).reflection x) = _
    simp only [charge,reflect_lin,radial,LinearIsometryEquiv.norm_map]
    ring
  have hs : sin t = 2 * sin (t/2) * cos (t/2) := by
    simpa only [show 2*(t/2) = t by ring] using sin_two_mul (t/2)
  have hc : cos t = 2 * cos (t/2)^2 - 1 := by
    simpa only [show 2*(t/2) = t by ring] using cos_two_mul (t/2)
  rw [flatten,hx,hx,linear_charge (azAxis t)]
  simp only [azAxis,dot,first,second,hs,hc]
  linear_combination -2 * u.y * charge (⟨0,1,0,by norm_num⟩ : Direction) x *
    sin_sq_add_cos_sq (t/2)

theorem on_circle {A B R : ℝ} (hr : 0 ≤ R) (he : A^2+B^2=R^2) :
    ∃ t : ℝ, ∀ d, A*cos d+B*sin d = R*cos (t+d) := by
  rcases hr.eq_or_lt with h|h
  · have ha : A = 0 := by nlinarith [sq_nonneg B]
    have hb : B = 0 := by nlinarith [sq_nonneg A]
    exact ⟨0,by simp [ha,hb,← h]⟩
  have h1 : -1 ≤ A/R := (le_div_iff₀ h).mpr (by nlinarith [sq_nonneg B])
  have h2 : A/R ≤ 1 := (div_le_one h).mpr (by nlinarith [sq_nonneg B])
  let t := arccos (A/R)
  have hc : cos t = A/R := cos_arccos h1 h2
  have hS : 0 ≤ R * sin t := mul_nonneg hr
    (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  have hC : R * cos t = A := by rw [hc]; field_simp
  have hE : (R*sin t)^2=B^2 := by
    linear_combination R^2 * sin_sq_add_cos_sq t - he - (R*cos t + A) * hC
  rcases le_total 0 B with hB|hB
  · have hs : R*sin t=B := by nlinarith
    refine ⟨-t,fun d => ?_⟩
    rw [cos_add,cos_neg,sin_neg]
    linear_combination -cos d * hC - sin d * hs
  · have hs : R*sin t= -B := by nlinarith
    refine ⟨t,fun d => ?_⟩
    rw [cos_add]
    linear_combination -cos d * hC + sin d * hs

theorem around_pole (u : Direction) (x : E) {h : ℝ} (hh : 0 ≤ h)
    (hu : u.z^2 + h^2 = 1) :
    ∃ y t : ℝ, |height x|^2+y^2 ≤ 1 ∧ 0 ≤ y ∧
      ∀ d, flatten u (turn d x) = lengthMass x * h * y * cos (t+d) := by
  let y := √(1-height x^2)
  have hz := height_bound x
  have h0 : 0 ≤ 1-height x^2 := by nlinarith [sq_abs (height x),abs_nonneg (height x)]
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy' : y^2 = 1-height x^2 := Real.sq_sqrt h0
  have hl := length_nonneg x
  have hx : charge first x ^ 2 + charge second x ^ 2 + charge pole x ^ 2 = lengthMass x ^ 2 := by
    unfold charge lengthMass
    linear_combination radial x ^ 2 * lin_square x
  rw [pole_eq] at hx
  have hw : charge first x ^ 2 + charge second x ^ 2 = (lengthMass x)^2*y^2 := by
    rw [hy']
    linarith only [hx]
  have he : (u.x * charge first x + u.y * charge second x)^2 +
      (u.x * charge second x - u.y * charge first x)^2 = (lengthMass x*h*y)^2 := by
    linear_combination (u.x^2+u.y^2)*hw+(lengthMass x)^2*y^2*(u.unit-hu)
  obtain ⟨t,ht⟩ := on_circle (by positivity) he
  refine ⟨y,t,by rw [sq_abs,hy']; linarith,hy,fun d => ?_⟩
  rw [turn_flatten,ht]

#print axioms around_pole
end
end N18.Radial
