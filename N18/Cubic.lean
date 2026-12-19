import N18.Weights

/-!
# Improving the estimate of the overlap

Write z for the fraction of the envelope consumed at a point. An upper
bound on its square lets us replace the old linear estimate by a sharper
one. The scalar inequality is certified by two nonnegative squares.
-/

namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

theorem cubic_bound {z : ℝ} (hz : 0 ≤ z) :
    z * (1 - z^2 - 1/9) ≤ 1 - z := by
  linarith only [mul_nonneg hz (sq_nonneg (z - 4/5)), sq_nonneg (z - 569/720)]

theorem cubic_room {w b r k : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hkw : w ≤ k) (hr : 0 < r) (he : k^2 = r + b^2) :
    2 * (max (w-b) 0 * ((k^2 - w^2)/(2*r))) - max (w-b) 0 / 9 ≤
      k - b - max (w-b) 0 ∧
    2 * (max (w-b) 0 * ((k^2 - w^2)/(2*r))) - max (w-b) 0 / 9 ≤
      max (w-b) 0 := by
  have hk := hw.trans hkw
  have hkb : 0 < k-b := by nlinarith
  rcases le_total b w with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    let z := (w-b)/(k-b)
    have hz : 0 ≤ z := div_nonneg (by linarith) hkb.le
    have hx : z * (k-b) = w-b := div_mul_cancel₀ _ hkb.ne'
    have ht : z ^ 2 ≤ (w^2-b^2)/r := by
      have h1 : (w-b) * (k+b) ≤ (w+b) * (k-b) := by nlinarith
      have h2 : z*(k+b) ≤ w+b := by
        rw [show z*(k+b) = (w-b)*(k+b)/(k-b) by unfold z; ring,
          div_le_iff₀ hkb]
        exact h1
      rw [le_div_iff₀ hr,show r = (k-b)*(k+b) by nlinarith]
      calc
        _ = (w-b)*(z*(k+b)) := by rw [← hx]; ring
        _ ≤ (w-b)*(w+b) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    have h3 : (k^2-w^2)/r ≤ 1-z^2 := by
      have hh : (k^2-w^2)/r + (w^2-b^2)/r = 1 := by
        rw [← add_div,show k^2-w^2+(w^2-b^2)=r by linarith,div_self hr.ne']
      linarith only [ht,hh]
    have h4 : 2 * ((w-b) * ((k^2 - w^2)/(2*r))) - (w-b) / 9 ≤
        (w-b)*(1-z^2-1/9) := by
      have aux := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h)
      rw [show (k^2 - w^2)/(2*r) = (k^2-w^2)/r/2 by ring]
      linarith only [aux]
    refine ⟨h4.trans ?_,h4.trans ?_⟩
    · have h5 := mul_le_mul_of_nonneg_right (cubic_bound hz) hkb.le
      calc
        _ = z * (1-z^2-1/9) * (k-b) := by rw [← hx]; ring
        _ ≤ (1-z)*(k-b) := h5
        _ = _ := by rw [sub_mul,one_mul,hx]
    · exact mul_le_of_le_one_right (by linarith) (by linarith [sq_nonneg z])
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero,zero_div,sub_zero,sub_zero]
    exact ⟨hkb.le,le_rfl⟩

def margin (p : ℝ) (u : Direction) (x : E) :=
  max (2 * reserve p u x - remainder p u x / 9) 0

theorem margin_int (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    Integrable (margin p u) :=
  (((reserve_integral hp hq u).1.const_mul 2).sub
    ((remainder_int p u).div_const 9)).pos_part

theorem margin_bounds (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    margin p u x ≤ avail p x - remainder p u x ∧ margin p u x ≤ remainder p u x := by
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
  have aux := cubic_room (abs_nonneg _) hb hw (scale_sq_pos hp hq)
    (show k ^ 2 = scale p ^ 2 + (bias p * |height x|)^2 by
      rw [he,capSq,mul_pow,sq_abs])
  rw [he,sq_abs] at aux
  have ha := mul_le_mul_of_nonneg_left
    (aux.1.trans (sub_le_sub (sub_le_sub hmajor le_rfl) le_rfl)) (length_nonneg x)
  have hc := mul_le_mul_of_nonneg_left aux.2 (length_nonneg x)
  refine ⟨max_le ?_ ((reserve_nonneg hp hq u x).trans (reserve_room hp hq u x)),
    max_le ?_ (le_max_right _ _)⟩
  all_goals
    have hm : max (lengthMass x * |reading p u x| -
        bias p * (lengthMass x * |height x|)) 0 =
        lengthMass x * max (|reading p u x| - bias p * |height x|) 0 := by
      rw [mul_max_of_nonneg _ _ (length_nonneg x),mul_zero,mul_sub,
        mul_left_comm (lengthMass x) (bias p)]
    simp only [reserve,avail,remainder,defect,amp_eq,pole_eq,major_eq,
      abs_mul,abs_of_nonneg (length_nonneg x),hm]
    linarith only [ha,hc]

#print axioms margin_bounds
end
end N18.Radial
