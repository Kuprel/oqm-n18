import N18.Wedge
import N18.Defect
import N18.Tradeoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The angle between the two steered axes

Flipping the second axis makes the two axes agree at zero bias.
Their half-angle and their distances from the origin after weighting
by the outcome probabilities control the amount of common mass.
-/

namespace N18.Radial
open MeasureTheory Real
noncomputable section
variable {p : ℝ}

def offset (p : ℝ) (u : Direction) := bias p * |u.z|

theorem offset_bounds (hp : 1/2 < p) (u : Direction) :
    0 ≤ offset p u ∧ offset p u ≤ bias p := by
  have hb := bias_pos hp
  exact ⟨mul_nonneg hb.le (abs_nonneg _),
    mul_le_of_le_one_right hb.le (abs_le.mpr u.z_bounds)⟩

theorem steer_angle (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    {r : ℝ} (he : r^2 * (1-offset p u^2) = bias p^2-offset p u^2) :
    dot (steer hp hq u true) (steer hp hq u false).neg = 1-2*r^2 := by
  have hd : den p u true * den p u false = 1-offset p u^2 := by
    simp only [den,sign,if_true,Bool.false_eq_true,if_false,offset,mul_pow,sq_abs]
    ring
  have h1 := (den_pos hp hq u true).ne'
  have h2 := (den_pos hp hq u false).ne'
  have h3 : scale p ^ 2 * (u.x^2+u.y^2) + u.z^2 - bias p^2 =
      (1-2*r^2)*(den p u true * den p u false) := by
    rw [hd]
    change sizeSq p u - _ = _
    rw [size_eq hp hq]
    simp only [offset,mul_pow,sq_abs] at he ⊢
    linarith only [he,scale_sq hp hq]
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  rw [← h3]
  simp only [dot,steer,Direction.neg,sign,Bool.false_eq_true,if_true,if_false]
  field_simp
  ring

theorem wedge_data (hp : 1/2 < p) (hq : p < 1)
    (h : 1/2 ≤ bias p) (h' : bias p ≤ 31/50) (u : Direction) :
    ∃ t k : ℝ, 0 < t ∧ t^2 = 1-offset p u^2 ∧ 0 < k ∧ k ≤ 1 ∧
      rate (bias p) ≤ k^2 * (1-offset p u) ∧
      rate (bias p) ≤ k^2 * (scale p*t) ∧
      (∫ x, discrepancy (steer hp hq u true) (steer hp hq u false).neg x) ≤
        (1-k) * (4*total pole) := by
  let c := bias p
  let v := offset p u
  have hv : 0 ≤ v ∧ v ≤ c := offset_bounds hp u
  have hc : c < 1 := lt_of_le_of_lt h' (by norm_num)
  have ht : 0 < 1-v^2 := by nlinarith
  have hc2 : 0 ≤ c^2-v^2 := by nlinarith
  let t := √(1-v^2)
  let r := √((c^2-v^2)/(1-v^2))
  have ht2 : t^2 = 1-v^2 := Real.sq_sqrt ht.le
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 * (1-v^2) = c^2-v^2 := by
    rw [show r^2 = _ from Real.sq_sqrt (div_nonneg hc2 ht.le),div_mul_cancel₀ _ ht.ne']
  have hr' : r ≤ c := by
    have hs : r^2 ≤ c^2 := by
      apply le_of_mul_le_mul_right _ ht
      rw [he]
      linarith only [mul_le_of_le_one_left (sq_nonneg v) (by nlinarith : c^2 ≤ 1)]
    nlinarith
  have hf : 0 ≤ factor c ∧ factor c ≤ 71/100 := by unfold factor; split <;> norm_num
  refine ⟨t,1-factor c*r,Real.sqrt_pos.mpr ht,ht2,?_,?_,
    along_rate h h' hv.1 hv.2 he,
    transverse_rate h h' (scale_nonneg p) (scale_sq hp hq) hr hr' he
      (sqrt_nonneg _) ht2,?_⟩
  · nlinarith only [mul_le_mul hf.2 (hr'.trans h') hr (by norm_num)]
  · exact sub_le_self _ (mul_nonneg hf.1 hr)
  have hi := Real.arcsin_nonneg.mpr hr
  have hj := Real.arcsin_le_pi_div_two r
  have hs := Real.sin_arcsin (by linarith : -1 ≤ r) (hr'.trans hc.le)
  have ha := steer_angle hp hq u he
  have ha' := angle_const hi hj hs (hr'.trans h') (k := factor c) (by
    unfold factor
    split
    · rename_i h0
      exact Or.inl ⟨hr'.trans h0,rfl⟩
    · exact Or.inr rfl)
  have h4 : -1 < dot (steer hp hq u true) (steer hp hq u false).neg := by
    rw [ha]
    nlinarith
  have h5 : cos (2 * arcsin r) ≤ dot (steer hp hq u true) (steer hp hq u false).neg := by
    rw [Real.cos_two_mul_eq_one_sub,hs,ha]
  refine (wedge_bound _ _ (by linarith) (by linarith) h4 h5).trans ?_
  rw [sub_sub_cancel]
  exact mul_le_mul_of_nonneg_right ha' (by have := total_pos pole; positivity)

#print axioms wedge_data
end
end N18.Radial
