import N18.FifthBound

/-! # A lower bound obtained by four choices of the horizontal coordinates -/
namespace N18.Frames
noncomputable section

theorem quartet (q u v : ℝ) :
    4 * max |q| ((|u|+|v|)*2/15) ≤
      |q+4/15*u| + |q-4/15*u| + |q+4/15*v| + |q-4/15*v| := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  refine max_le ?_ ?_
  · rw [abs_eq_max_neg]
    rcases le_total q 0 with h|h
    · rw [max_eq_right (by linarith)]
      linarith only [neg_le_abs (q+4/15*u),neg_le_abs (q-4/15*u),
        neg_le_abs (q+4/15*v),neg_le_abs (q-4/15*v)]
    · rw [max_eq_left (by linarith)]
      linarith only [le_abs_self (q+4/15*u),le_abs_self (q-4/15*u),
        le_abs_self (q+4/15*v),le_abs_self (q-4/15*v)]
  · have he (u : ℝ) : 8/15*|u| ≤ |q+4/15*u|+|q-4/15*u| := by
      have h := abs_sub (q+4/15*u) (q-4/15*u)
      rwa [show q+4/15*u-(q-4/15*u)=8/15*u by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8/15)] at h
    linarith only [he u,he v]

theorem small_profile {z : ℝ} (h : |z| ≤ 1/5) : |profile z| ≤ |z| := by
  rw [profile_abs (h.trans (by norm_num))]
  have h0 : 0 ≤ 15-70*|z|^2+63*|z|^4 := by
    nlinarith only [h,abs_nonneg z,sq_nonneg (|z|^2)]
  unfold profile zonal
  linarith only [mul_nonneg (abs_nonneg z) h0]

theorem quartet_floor {x y z : ℝ} (he : x^2+y^2+z^2=1) :
    4*(|profile z|+max (1/8-|z|) 0) ≤
      |profile z+4/15*fifth x y| + |profile z-4/15*fifth x y| +
      |profile z+4/15*fifth y x| + |profile z-4/15*fifth y x| := by
  refine le_trans ?_ (quartet _ _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases h : |z| ≤ 1/8
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have hw : (15/16)^2 ≤ (|fifth x y| + |fifth y x|)^2 := by
      have hz : 63/64 ≤ x^2+y^2 := by
        nlinarith only [he,h,sq_abs z,abs_nonneg z]
      have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 63/64) hz 5
      linarith only [hq,fifth_sq x y,sq_abs (fifth x y),sq_abs (fifth y x),
        mul_nonneg (abs_nonneg (fifth x y)) (abs_nonneg (fifth y x))]
    have hv := abs_le_of_sq_le_sq hw (by positivity)
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤15/16)] at hv
    apply le_trans _ (le_max_right _ _)
    linarith only [small_profile (h.trans (by norm_num)),hv]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),add_zero]
    exact le_max_left _ _

#print axioms quartet_floor
end
end N18.Frames
