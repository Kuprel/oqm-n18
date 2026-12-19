import N18.PoleGap

namespace N18.Radial
open MeasureTheory
noncomputable section

theorem price_tail {c a r L Z T X : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1/2) (ha : a ≤ 1) (hb : 1-a ≤ c/2)
    (hr : (1+c)*r = 1-a)
    (hZ : 0 ≤ Z) (hl : Z ≤ L) (_hX : 0 ≤ X)
    (ht : |T| ≤ L-(1-c^2)*(L-X)-c^2/2*(L-Z)) :
    price c a (a+2*c*r) L Z T ≤ 2*(1-c^2)*max (X-(1-r)*L) 0 := by
  have hr0 : 0 ≤ r := by
    apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 1+c)
    rw [hr]
    linarith
  have _hL := hZ.trans hl
  have h1 : 0 ≤ 1-c^2 := by nlinarith
  have hA : 0 ≤ a := by linarith
  have hD : 0 ≤ L-c*Z := by
    linarith only [hl,mul_le_mul_of_nonneg_right hc' hZ,hZ]
  have hprice : max |T| (c*Z)-a*L-(1-a)*c*Z ≤ (1-c^2)*max (X-(1-r)*L) 0 := by
    have hz := mul_nonneg h1 (le_max_right (X-(1-r)*L) 0)
    have ht' := mul_le_mul_of_nonneg_left (le_max_left (X-(1-r)*L) 0) h1
    have h2 := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hb)) (sub_nonneg.mpr hl)
    rcases max_choice |T| (c*Z) with he|he
    · rw [he]
      linarith only [ht,ht',h2,congrArg (· * ((1-c)*L)) hr]
    · rw [he]
      linarith only [hz,mul_nonneg hA hD]
  have hq : (1+c)*Z ≤ taper c L Z := by
    unfold taper
    have h : 1 ≤ 1/c := (one_le_div hc).mpr (by linarith)
    exact le_min (mul_le_mul_of_nonneg_right (by linarith) hZ) (by linarith)
  have hcost := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) hc.le) hr0)
  simp only [price]
  rw [mul_assoc 2 (1-c^2),two_mul ((1-c^2) * max (X-(1-r)*L) 0)]
  apply add_le_add (max_le hprice (mul_nonneg h1 (le_max_right _ _)))
  refine max_le ?_ (mul_nonneg h1 (le_max_right _ _))
  linarith only [hprice,hcost,congrArg (· * (2*c*Z)) hr]

theorem balance_tail (u : Direction) {p a : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h : bias p ≤ 1/2) (ha : a ≤ 1) (hb : 1-a ≤ bias p / 2) :
    ∃ b, balance p u a b ≤ (1-a)*(1-b) := by
  let c := bias p
  have hc : 0 < c := bias_pos hp
  have hc' : c ≤ 1/2 := h
  have h1 : 0 ≤ 1-c^2 := by nlinarith
  let r := (1-a)/(1+c)
  have hr : (1+c)*r = 1-a := mul_div_cancel₀ _ (by positivity)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) (by positivity)
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by dsimp [c] at *; linarith)
  let b := a + 2*c*r
  refine ⟨b,?_⟩
  obtain ⟨w,hw⟩ := pole_gap hp hq u
  have hi : ∫ x, bill p u a b x ≤
      ∫ x, 2*(1-c^2) * twins w (1-r) x := by
    apply integral_mono (bill_int _ _ _ _) ((twins_int _ _).const_mul _)
    intro x
    refine le_trans (price_tail hc hc' ha hb hr (abs_nonneg _) (abs_charge_le pole x)
       (abs_nonneg _) (hw x)) ?_
    exact mul_le_mul_of_nonneg_left (max_le (twins_bound w _ x) (twins_pos w _ x))
      (by positivity)
  have hw' : ∫ x, twins w (1-r) x = r^2 * total pole := by
    rcases hr0.eq_or_lt with hh|hh
    · have hz (x : E) : twins w (1-r) x = 0 := by
        rw [← hh,sub_zero,twins,cap,cap,one_mul,
          max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (abs_charge_le w x))),
          max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (abs_charge_le w.neg x))),
          zero_add]
      simp_rw [hz]
      simp [← hh]
    · rw [twins_sum w (by linarith) (by linarith),sub_sub_cancel]
  rw [integral_const_mul,hw'] at hi
  unfold balance
  rw [div_le_iff₀ (mul_pos (by norm_num) (total_pos pole))]
  refine hi.trans (le_of_eq ?_)
  unfold b
  rw [show 1-(a+2*c*r)=(1-c)*r by linarith only [hr],← hr]
  ring

#print axioms balance_tail
end
end N18.Radial
