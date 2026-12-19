import N18.TwistCost

namespace N18.Frames
open N18.Radial MeasureTheory Set
open scoped RealInnerProductSpace Classical
noncomputable section

variable {p : ℝ} (D : Finset Direction) (d : Blend)
variable (hp : 1/2 < p) (hq : p < 1) (u : Direction)

theorem lump_mean {a : ℝ} (ha : |a| ≤ 4/15) (k : Pattern D) :
    |prior p u true * lump D a k (steer hp hq u true) +
      prior p u false * lump D a k (steer hp hq u false)| ≤
      (bias p + 47/120) * block D a k (fun _ => 1) := by
  have hi (b : Bool) := ((continuous_integrable
    (field_cont a (steer hp hq u b))).indicator (region_meas D a k)).const_mul (prior p u b)
  unfold lump block
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi true) (hi false),
    ← integral_const_mul]
  refine le_trans abs_integral_le_integral_abs
    (integral_mono ((hi true).add (hi false)).abs
      (((integrable_const _).indicator (region_meas D a k)).const_mul _) ?_)
  intro R
  by_cases hR : R ∈ region D a k
  · simp only [indicator_of_mem hR,mul_one]
    exact field_mean hp hq u ha R
  · simp [hR]

theorem amount_mean (hd : d.hi ≤ 4/15) (k : Pattern D) :
    |prior p u true * amount D d k (steer hp hq u true) +
      prior p u false * amount D d k (steer hp hq u false)| ≤
      (bias p + 47/120) * chance D d k / d.normFactor := by
  let m (a : ℝ) := prior p u true * lump D a k (steer hp hq u true) +
      prior p u false * lump D a k (steer hp hq u false)
  have hl : |m d.lo| ≤ _ := lump_mean D hp hq u
    (show |d.lo| ≤ 4/15 by rw [abs_of_nonneg d.lower]; exact d.order.trans hd) k
  have hu : |m d.hi| ≤ _ := lump_mean D hp hq u
    (show |d.hi| ≤ 4/15 by rw [abs_of_nonneg (d.lower.trans d.order)]; exact hd) k
  have he : prior p u true * amount D d k (steer hp hq u true) +
      prior p u false * amount D d k (steer hp hq u false) =
      (d.wt * m d.lo + (1-d.wt) * m d.hi) / d.normFactor := by
    unfold amount m
    ring
  rw [he,abs_div,abs_of_pos d.factor_pos]
  apply div_le_div_of_nonneg_right _ d.factor_pos.le
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg d.prob.1,abs_of_nonneg (sub_nonneg.mpr d.prob.2),chance]
  linarith only [mul_le_mul_of_nonneg_left hl d.prob.1,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr d.prob.2)]

theorem amount_price (hd : d.hi ≤ 4/15) (hc : bias p ≤ 1/10)
    (k : Pattern D) (s : Bool) :
    prior p u true * max (sign s * amount D d k (steer hp hq u true)) 0 +
    prior p u false * max (sign s * amount D d k (steer hp hq u false)) 0 ≤
      p * (93/50) * chance D d k := by
  have hu := chance_nonneg D d k
  have h0 : 0 ≤ p := by linarith
  have hp0 (b : Bool) : 0 ≤ prior p u b := div_nonneg (den_pos hp hq u b).le (by norm_num)
  have hp1 (b : Bool) : prior p u b ≤ p := by
    have hv := u.z_bounds
    cases b <;> norm_num [prior,den,sign,bias] <;> nlinarith
  have hs : |sign s| = 1 := by cases s <;> norm_num [sign]
  have ht (b : Bool) : prior p u b * (sign s * amount D d k (steer hp hq u b)) ≤
      p * (93/50) * chance D d k := by
    rw [mul_assoc p]
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (hp0 b)) ?_
    rw [abs_mul,hs,one_mul]
    exact mul_le_mul (hp1 b) (amount_bound D d k _) (abs_nonneg _) h0
  have hb := amount_mean D d hp hq u hd k
  rw [max_def,max_def]
  split_ifs
  · rw [mul_zero,mul_zero,add_zero]
    positivity
  · simpa using ht false
  · simpa using ht true
  · rw [mul_left_comm _ (sign s),mul_left_comm (prior _ _ false) (sign s),← mul_add]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,hs,one_mul]
    refine le_trans hb ((div_le_iff₀ d.factor_pos).mpr ?_)
    have h1 : bias p + 47/120 ≤ p * (93/50) * (63/128) := by unfold bias at *; linarith
    linarith only [mul_le_mul_of_nonneg_right h1 hu,
      mul_le_mul_of_nonneg_left d.floor (show 0 ≤ p * (93/50) * chance D d k by positivity)]

#print axioms amount_price
end
end N18.Frames
