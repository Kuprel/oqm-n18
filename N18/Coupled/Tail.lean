import N18.Coupled.Point

/-! # The last part of the cut interval, 0.992 ≤ a ≤ 1 -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

theorem cap_bound {p e k j r : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hc : 0.2 ≤ bias p) (hu : bias p ≤ 1/4) (he : 0 ≤ e) (he' : e ≤ 0.008)
    (hj : 0 ≤ j) (hj' : j ≤ 2) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hb : 0 ≤ 1.8+0.08*k) (hm : j^2+r^2 ≤ 1.875*(1.8+0.08*k))
    (ht : ∀ L Z, 0 ≤ Z → Z ≤ L → Heights k j r L Z) :
    Pass p (1-e) (k*e) (1-1.8*e) (0.08*e) 0 := by
  intro u
  let s := 1-bias p^2
  have hsq : 0.9375 ≤ s := by unfold s; nlinarith
  have hs : 0 < s := by linarith
  obtain ⟨w,hw⟩ := Extension.polygon_gap hp hq u
  obtain ⟨i₁,h₁⟩ := Extension.cap_integral w hs (mul_nonneg hj he) (by nlinarith)
  obtain ⟨i₂,h₂⟩ := Extension.cap_integral w hs (mul_nonneg hr he) (by nlinarith)
  have hi : ∫ x, price p u (1-e) (k*e) (1-1.8*e) (0.08*e) x ≤
      ∫ x, max (s*(|charge w x|-lengthMass x)+j*e*lengthMass x) 0 +
           max (s*(|charge w x|-lengthMass x)+r*e*lengthMass x) 0 := by
    apply integral_mono (price_int _ _ _ _ _ _) (i₁.add i₂)
    intro x
    exact tail_point hc hu he he' hj' (abs_nonneg _) (abs_charge_le pole x) (hw x)
      (ht _ _ (abs_nonneg _) (abs_charge_le pole x))
  rw [integral_add i₁ i₂,h₁,h₂] at hi
  rw [average,zero_pow (by decide : 2 ≠ 0), add_zero,div_le_iff₀ (mul_pos (by norm_num) (total_pos pole))]
  apply hi.trans
  have hjs : j^2+r^2 ≤ 2*s*(1.8+0.08*k) := by
    linarith only [hm,mul_le_mul_of_nonneg_right hsq hb]
  rw [← add_mul,← add_div]
  rw [show (1-(1-e))*(1-(1-1.8*e))+k*e*(0.08*e) = e^2*(1.8+0.08*k) by ring,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (total_pos pole).le
  rw [div_le_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_right hjs (sq_nonneg e)]

theorem tail {p a v : ℝ} (hp : 1/2 < p) (hq : p < 1) (hc : 0.2 ≤ bias p)
    (hu : bias p ≤ 1/4) (ha : 0.992 ≤ a) (hv : Range (1/4) a v) (u : Direction) :
    ∃ b g, average p u a v b g ≤ (1-a)*(1-b)+v*g := by
  let e := 1-a
  have he : 0 ≤ e := sub_nonneg.mpr hv.2.1
  have he' : e ≤ 0.008 := by unfold e; linarith
  have ht₁ := cap_bound (k:=-1) (j:=1.61) (r:=0.75) hp hq hc hu he he'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hz hl => (cap_heights hz hl).2.2.1)
  have ht₂ := cap_bound (k:=0.25) (j:=1.59) (r:=0.89) hp hq hc hu he he'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hz hl => (cap_heights hz hl).2.2.2)
  have hl : -1*e ≤ v := by unfold e; linarith only [(max_le_iff.mp hv.2.2.1).2]
  have hr : v ≤ 0.25*e := by unfold e; linarith only [(le_min_iff.mp hv.2.2.2).2]
  have H := vertical ht₁ ht₂ hl hr u
  rw [show 1-e=a by unfold e; ring,zero_pow (by decide : 2 ≠ 0),add_zero] at H
  exact ⟨_,_,H⟩

#print axioms tail
end
end N18.Coupled
