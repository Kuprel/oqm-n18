import N18.Mutual
import N18.WedgeData
import N18.Reserve

namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

theorem clamp_scaled {τ d z : ℝ} (ht : 0 < τ) (hd : τ ≤ d)
    (r : ℝ) (hr : 0 ≤ r) (hz : 0 ≤ clamp r z) :
    τ * clamp r z ≤ max (d*z) 0 := by
  rcases le_total 0 z with h|h
  · rw [clamp_pos hr h]
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)
      ((mul_le_mul_of_nonneg_right hd h).trans (le_max_left _ _))
  · have hw : clamp r z ≤ 0 := max_le (by linarith) ((min_le_right _ _).trans h)
    rw [le_antisymm hw hz,mul_zero]
    exact le_max_right _ _

theorem clamp_symm {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    clamp r (-z) = -clamp r z := by
  rcases le_total 0 z with h|h
  · rw [clamp_neg hr (neg_nonpos.mpr h),clamp_pos hr h,neg_neg]
  · rw [clamp_pos hr (neg_nonneg.mpr h),clamp_neg hr h,neg_neg]

theorem shared_scaled {s t r τ d e A B : ℝ} (hr : 0 ≤ r)
    (ht : 0 < τ) (hd : τ ≤ d) (he : τ ≤ e)
    (hs : d*s = A+B) (hu : e*t = A-B) :
    τ * ((|clamp r s|+|clamp r t|-|clamp r s-clamp r t|)/2) ≤ max (|A|-|B|) 0 := by
  have hx := le_max_right (|A|-|B|) 0
  have hh (x y : ℝ) (h1 : τ*x ≤ max (A+B) 0) (h2 : τ*y ≤ max (A-B) 0) :
      τ*((x+y-|x-y|)/2) ≤ max (|A|-|B|) 0 := by
    rcases le_total 0 B with hb|hb
    · rw [abs_of_nonneg hb]
      have hl : max (A-B) 0 ≤ max (|A|-B) 0 := max_le_max (by linarith only [le_abs_self A]) le_rfl
      linarith only [h2,hl,mul_le_mul_of_nonneg_left (le_abs_self (x-y)) ht.le]
    · rw [abs_of_nonpos hb,sub_neg_eq_add]
      have hl : max (A+B) 0 ≤ max (|A|+B) 0 := max_le_max (by linarith only [le_abs_self A]) le_rfl
      linarith only [h1,hl,mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) ht.le]
  rcases le_total 0 (clamp r s) with h|h <;> rcases le_total 0 (clamp r t) with j|j
  · rw [abs_of_nonneg h,abs_of_nonneg j]
    apply hh
    · rw [← hs]; exact clamp_scaled ht hd _ hr h
    · rw [← hu]; exact clamp_scaled ht he _ hr j
  · rw [abs_of_nonneg h,abs_of_nonpos j,abs_of_nonneg (sub_nonneg.mpr (j.trans h))]
    linarith only [hx]
  · rw [abs_of_nonpos h,abs_of_nonneg j,abs_of_nonpos (sub_nonpos.mpr (h.trans j))]
    linarith only [hx]
  · rw [abs_of_nonpos h,abs_of_nonpos j]
    have h1 := clamp_scaled (z := -s) ht hd r hr (by rw [clamp_symm hr]; linarith)
    have h2 := clamp_scaled (z := -t) ht he r hr (by rw [clamp_symm hr]; linarith)
    rw [clamp_symm hr,mul_neg,mul_neg,hs] at h1
    rw [clamp_symm hr,mul_neg,mul_neg,hu] at h2
    rcases le_total 0 B with hb|hb
    · rw [abs_of_nonneg hb]
      have hl : max (-(A+B)) 0 ≤ max (|A|-B) 0 :=
        max_le_max (by linarith only [neg_le_abs A]) le_rfl
      linarith only [h1,hl,mul_le_mul_of_nonneg_left (le_abs_self (clamp r s-clamp r t)) ht.le]
    · rw [abs_of_nonpos hb]
      have hl : max (-(A-B)) 0 ≤ max (|A|- -B) 0 :=
        max_le_max (by linarith only [neg_le_abs A]) le_rfl
      linarith only [h2,hl,mul_le_mul_of_nonneg_left (neg_le_abs (clamp r s-clamp r t)) ht.le]

theorem shared_limit (v w : Direction) {b : ℝ} (hb : 0 ≤ b) (x : E) :
    sharedClip v w b x ≤ b * lengthMass x := by
  have h : |clipped v b x| ≤ b * lengthMass x := by
    unfold clipped clamp
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [mul_nonneg hb (length_nonneg x)])
      (min_le_left _ _)⟩
  unfold sharedClip
  linarith only [h,abs_sub_abs_le_abs_sub (clipped w b x) (clipped v b x),
    abs_sub_comm (clipped w b x) (clipped v b x)]

theorem shared_pointwise (hp : 1/2 < p) (hq : p < 1) (u : Direction) {b : ℝ}
    (hb : 0 ≤ b) (x : E) :
    (1-offset p u) * sharedClip (steer hp hq u true) (steer hp hq u false).neg b x ≤
      remainder p u x := by
  have h := bias_pos hp
  have ht : 0 < 1-offset p u := by
    linarith only [(offset_bounds hp u).2,show bias p < 1 by unfold bias; linarith]
  have hd (a : Bool) : 1-offset p u ≤ den p u a := by
    cases a <;> simp only [den,sign,if_true,Bool.false_eq_true,if_false,offset] <;>
      linarith only [mul_le_mul_of_nonneg_left (neg_le_abs u.z) h.le,
        mul_le_mul_of_nonneg_left (le_abs_self u.z) h.le]
  have he (a : Bool) : den p u a * charge (steer hp hq u a) x =
      bias p * charge pole x + sign a * amp p u x := by
    rw [linear_charge]
    simp only [steer,amp]
    field_simp [(den_pos hp hq u a).ne']
    ring
  unfold remainder
  rw [← abs_of_pos h,← abs_mul]
  apply shared_scaled (mul_nonneg hb (length_nonneg x)) ht (hd true) (hd false)
  · rw [he]
    simp [sign,add_comm]
  · rw [charge,neg_lin,mul_neg,← charge,mul_neg,he]
    simp [sign]
    ring

#print axioms shared_pointwise
end
end N18.Radial
