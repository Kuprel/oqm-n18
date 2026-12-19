import N18.Extension.Projection
import N18.Extension.Test

/-!
# The final segment of cut masses

For a cut of large first-offer mass a, use b = a. Two spherical caps
of different heights bound the two positive parts. Their combined
integral is at most (1-a)².
-/

namespace N18.Extension
open Radial MeasureTheory
noncomputable section

theorem tail_point {c a L Z X T : ℝ} (hc : 0 < c) (hu : c ≤ 3/10)
    (ha : 9/10 ≤ a) (ha' : a ≤ 1) (hm : (1-a)*c/2 ≤ c^2/2 - 2*a*δ)
    (hz : 0 ≤ Z) (hl : Z ≤ L)
    (ht : |T| ≤ L-(1-c^2)*(L-X)-c^2/2*gap L Z) :
    let R := max (|T|-c*Z) 0
    let S := base L Z-c*Z+tip L Z
    let N := base L Z+c*Z+11*tip L Z
    max (R-a*S) 0 + max (R+2*c*Z-a*N) 0 ≤
      max ((1-c^2)*(X-L)+(1-a)*(1-c/2)*L) 0 +
      max ((1-c^2)*(X-L)+(1-a)*(1+c/8)*L) 0 := by
  have h0 := hz.trans hl
  have hap : 0 ≤ a := by linarith
  have he : 0 ≤ 1-a := by linarith
  let V := max (2*Z-L) 0
  have hv : 0 ≤ V := le_max_right _ _
  have hv' : 2*Z-L ≤ V := le_max_left _ _
  have hvz : V ≤ Z := max_le (by linarith) hz
  have hg : L-Z ≤ gap L Z := by unfold gap; linarith only [hvz]
  have hg0 : 0 ≤ gap L Z := (sub_nonneg.mpr hl).trans hg
  have e₁ : base L Z-c*Z+tip L Z = L-c*Z-2*δ*gap L Z := by
    unfold base tip gap
    ring
  have e₂ : base L Z+c*Z+11*tip L Z = L+c*Z-2*δ*gap L Z+10*δ*V := by
    unfold base tip gap V
    ring
  dsimp only
  rcases max_choice (|T|-c*Z) 0 with hr|hr
  · rw [hr,e₁,e₂]
    have hh := mul_le_mul_of_nonneg_right hm hg0
    have hp : 0 ≤ (1-a)*c := mul_nonneg he hc.le
    have hvb : 7/8*((1-a)*c) ≤ 10*a*δ := by
      unfold δ
      linarith only [mul_le_mul_of_nonneg_left hu he,ha]
    apply add_le_add
    · exact max_le_max (by linarith only [ht,hh,mul_le_mul_of_nonneg_left hg hp,mul_nonneg hp hz]) le_rfl
    · have hb : Z-gap L Z/2-L/8 ≤ 7/8*V := by
        unfold gap
        linarith only [hv']
      exact max_le_max (by linarith only [ht,hh,mul_le_mul_of_nonneg_left hb hp,
        mul_le_mul_of_nonneg_right hvb hv]) le_rfl
  · have ht' : 0 ≤ tip L Z := mul_nonneg δ_pos.le hv
    have hS : 0 ≤ base L Z-c*Z+tip L Z := by
      unfold base δ
      linarith only [ht',hl,hz,mul_le_mul_of_nonneg_right hu hz]
    have hN : 9/10*Z ≤ base L Z+c*Z+11*tip L Z := by
      unfold base δ
      linarith only [ht',hl,hz,mul_nonneg hc.le hz]
    have hq : 2*c*Z ≤ a*(base L Z+c*Z+11*tip L Z) := by
      linarith only [mul_le_mul_of_nonneg_left hN hap,
        mul_le_mul_of_nonneg_right ha hz,mul_le_mul_of_nonneg_right hu hz,hz]
    rw [hr,zero_add,max_eq_right (by linarith only [mul_nonneg hap hS]),
        max_eq_right (sub_nonpos.mpr hq)]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- A cap integral, including the degenerate cap of zero height. -/
theorem cap_integral (w : Direction) {s k : ℝ} (hs : 0 < s) (hk : 0 ≤ k) (hk' : k ≤ s) :
    Integrable (fun x => max (s*(|charge w x|-lengthMass x)+k*lengthMass x) 0) ∧
    (∫ x, max (s*(|charge w x|-lengthMass x)+k*lengthMass x) 0) =
      k^2/s * total pole := by
  have hi : Integrable (fun x => max (s*(|charge w x|-lengthMass x)+k*lengthMass x) 0) :=
    ((((int_charge w).abs.sub lengthMass_int).const_mul s).add (lengthMass_int.const_mul k)).pos_part
  refine ⟨hi,?_⟩
  rcases hk.eq_or_lt with hh|hk0
  · rw [← hh]
    have e (x : E) : max (s*(|charge w x|-lengthMass x)) 0 = 0 :=
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (abs_charge_le w x)))
    simp [e]
  let b := 1-k/s
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hs).mpr hk')
  have hb' : b < 1 := sub_lt_self _ (div_pos hk0 hs)
  have he (x : E) : max (s*(|charge w x|-lengthMass x)+k*lengthMass x) 0 =
      s*twins w b x := by
    have hn : charge w.neg x = -charge w x := by rw [charge,neg_lin,mul_neg,charge]
    have hz := mul_nonneg hb (length_nonneg x)
    have hw : twins w b x = max (|charge w x|-b*lengthMass x) 0 := by
      rw [twins,cap,cap,hn]
      rcases le_total 0 (charge w x) with h|h
      · rw [abs_of_nonneg h,max_eq_right
          (show -charge w x - b*lengthMass x ≤ 0 by linarith),add_zero]
      · rw [abs_of_nonpos h,max_eq_right
          (show charge w x - b*lengthMass x ≤ 0 by linarith),zero_add]
    rw [hw,mul_max_of_nonneg _ _ hs.le,mul_zero]
    congr 1
    unfold b
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul,twins_sum w hb hb']
  unfold b
  field_simp
  ring

theorem tail_bound {p a : ℝ} (u : Direction) (hp : 1/2 < p) (hq : p < 1)
    (hu : bias p ≤ 3/10) (ha : 9/10 ≤ a) (ha' : a ≤ 1)
    (hm : (1-a)*bias p/2 ≤ (bias p)^2/2 - 2*a*δ) :
    meanCost p u a a ≤ (1-a)*(1-a) := by
  let c := bias p
  let s := 1-c^2
  have hc : 0 < c := bias_pos hp
  have hc' : c ≤ 3/10 := hu
  have hs : 9/10 ≤ s := by unfold s; nlinarith
  have hs' : 0 < s := by linarith
  let m := (1-a)*(1-c/2)
  let n := (1-a)*(1+c/8)
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (by linarith)
  have hn0 : 0 ≤ n := mul_nonneg (by linarith) (by linarith)
  have hm1 : m ≤ s := by unfold m; nlinarith
  have hn1 : n ≤ s := by unfold n; nlinarith
  have hsq : m^2+n^2 ≤ 2*s*((1-a)*(1-a)) := by
    have h : (1-c/2)^2+(1+c/8)^2 ≤ 2*s := by unfold s; nlinarith
    unfold m n
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (1-a))]
  obtain ⟨w,hw⟩ := polygon_gap hp hq u
  obtain ⟨im,em⟩ := cap_integral w hs' hm0 hm1
  obtain ⟨ine,ene⟩ := cap_integral w hs' hn0 hn1
  have hi : ∫ x, chargeCost p u a a x ≤
      ∫ x, max (s*(|charge w x|-lengthMass x)+m*lengthMass x) 0 +
           max (s*(|charge w x|-lengthMass x)+n*lengthMass x) 0 := by
    apply integral_mono (chargeCost_int _ _ _ _) (im.add ine)
    intro x
    have hE : upperPart p u a a x = remainder p u x + 2*c*|charge pole x| -
        a*(baseFn x+c*|charge pole x|+11*tipFn x) := by
      unfold upperPart topFee north primary c
      ring
    rw [chargeCost,hE]
    exact tail_point hc hc' ha ha' hm (abs_nonneg _) (abs_charge_le pole x) (hw x)
  rw [integral_add im ine,em,ene] at hi
  rw [meanCost,div_le_iff₀ (mul_pos (by norm_num) (total_pos pole))]
  apply hi.trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hsq (total_pos pole).le]

end
end N18.Extension
