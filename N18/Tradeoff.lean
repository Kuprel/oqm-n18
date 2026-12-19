import N18.Steering

/-!
# Scalar bounds used in the overlap estimate

Here c is the bias, v is c times the absolute axial coordinate of Alice's
direction, and r is the sine of half the angle between the two projections.
-/

namespace N18.Radial
noncomputable section

def rate (c : ℝ) := (11:ℝ)/10 - 3*c/2
def factor (c : ℝ) := if c ≤ 29/50 then (69:ℝ)/100 else 71/100

variable {c v r s : ℝ}

theorem along_cost (h : 1/2 ≤ c) (h' : c ≤ 31/50) (hv : 0 ≤ v) :
    ∃ L : ℝ, (∀ z : ℝ, L ≤ (1-factor c*z)^2 + (5/4)*z^2) ∧
      rate c * (1+v) + 5/4*(c^2-v^2) ≤ L * (1-v^2) := by
  have hh : rate c + (5/4)*c^2 ≤ 53/80 := by
    unfold rate
    nlinarith only [mul_nonneg (show 0 ≤ c-1/2 by linarith) (show 0 ≤ 7/10-c by linarith)]
  unfold factor
  split
  · refine ⟨724/1000,fun z => ?_,?_⟩
    · linarith only [sq_nonneg (17261*z-6900)]
    · have h0 : rate c ≤ 7/20 := by unfold rate; linarith
      linarith only [hh,mul_le_mul_of_nonneg_right h0 hv,sq_nonneg (3*v-1),sq_nonneg v]
  · rename_i hx
    refine ⟨712/1000,fun z => ?_,?_⟩
    · linarith only [sq_nonneg (17541*z-7100)]
    · have h0 : rate c ≤ 23/100 := by unfold rate; linarith
      linarith only [hh,mul_le_mul_of_nonneg_right h0 hv,sq_nonneg (4*v-1),hv,sq_nonneg v]

theorem along_rate (h : 1/2 ≤ c) (h' : c ≤ 31/50)
    (hv : 0 ≤ v) (hv' : v ≤ c)
    (he : r^2 * (1-v^2) = c^2-v^2) :
    rate c ≤ (1-factor c*r)^2 * (1-v) := by
  obtain ⟨L,hL,hvL⟩ := along_cost h h' hv
  have hw : 0 ≤ 1-v^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right (hL r) hw
  apply le_of_mul_le_mul_right _ (show 0 < 1+v by linarith)
  -- keep the error term as a single product
  rw [add_mul, mul_assoc (5/4:ℝ),he] at hh
  linarith only [hh,hvL]

theorem transverse_cost (h : 1/2 ≤ c) (h' : c ≤ 31/50)
    (hs : 0 ≤ s) (he : s^2 = 1-c^2) :
    rate c ≤ s*(1-factor c*c)^2 := by
  unfold factor rate
  split
  · by_cases hc : c ≤ 11/20
    · have hv : 82/100 ≤ s := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hv (sq_nonneg (1-69/100*c))
      linarith only [hh,sq_nonneg (c-1/2),h]
    · have hv : 4/5 ≤ s := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hv (sq_nonneg (1-69/100*c))
      linarith only [hh,sq_nonneg (c-11/20),hc]
  · rename_i hx
    have hv : 78/100 ≤ s := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hv (sq_nonneg (1-71/100*c))
    linarith only [hh,sq_nonneg (c-29/50),hx]

theorem transverse_rate (h : 1/2 ≤ c) (h' : c ≤ 31/50)
    (hs : 0 ≤ s) (he : s^2 = 1-c^2) (hr : 0 ≤ r) (hr' : r ≤ c)
    (hf : r^2 * (1-v^2) = c^2-v^2) {t : ℝ} (ht : 0 ≤ t) (ht' : t^2 = 1-v^2) :
    rate c ≤ (1-factor c*r)^2 * (s*t) := by
  let A := factor c
  have ha : 69/100 ≤ A ∧ A ≤ 71/100 := by unfold A factor; split <;> norm_num
  have h1 : 0 ≤ (A-c)*(1-A*r) := by
    apply mul_nonneg (by linarith)
    nlinarith only [mul_le_mul ha.2 hr' hr (by norm_num),h']
  have h2 : 0 ≤ (A-r)*(1-A*c) := by
    apply mul_nonneg (by linarith)
    nlinarith only [mul_le_mul ha.2 h' (by linarith : 0 ≤ c) (by norm_num)]
  have h3 : (1-A*c)^2 * (1-r^2) ≤ (1-A*r)^2 * (1-c^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr') (add_nonneg h1 h2)]
  have hw : (1-A*c)^2 ≤ (1-A*r)^2 * (1-v^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-r^2 by nlinarith)
    rw [mul_assoc _ (1-v^2), show (1-v^2)*(1-r^2) = 1-c^2 by linarith only [hf]]
    exact h3
  have hw' : 1-v^2 ≤ t := by nlinarith [sq_nonneg v]
  refine (transverse_cost h h' hs he).trans ?_
  rw [← mul_assoc, mul_comm ((1-factor c*r)^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.trans
    (mul_le_mul_of_nonneg_left hw' (sq_nonneg _))) hs

#print axioms along_rate
#print axioms transverse_rate
end
end N18.Radial
