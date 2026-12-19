import N18.Coupled.Chord
import N18.Budget

/-! # The zero-mass anchor for the coupled law -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

theorem start_bound {L Z : ℝ} (hz : 0 ≤ Z) (hl : Z ≤ L) :
    0.5828*Q L Z - 0.14*F L Z ≤ 2*Z := by
  unfold F Q
  rcases le_total Z (0.228*L) with h|h
  · rw [ramp_zero _ h,ramp_zero 0.287 (by linarith),ramp_zero 0.327 (by linarith)]
    linarith
  rw [ramp_eq _ h]
  rcases le_total Z (0.287*L) with k|k
  · rw [ramp_zero _ k,ramp_zero 0.327 (by linarith)]
    linarith
  rw [ramp_eq _ k]
  rcases le_total Z (0.327*L) with y|y
  · rw [ramp_zero _ y]
    linarith
  rw [ramp_eq _ y]
  linarith

def first (c : ℝ) := Knot.mk 0 (0.5828*c) (-0.14*c) 0

theorem start {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    (first (bias p)).Valid p := by
  let b := 0.5828*bias p
  let g := -0.14*bias p
  suffices pass : Pass p 0 0 b g 0 by
    have hl : lo 0 = 0 := by norm_num [lo]
    have hu : hi 0 = 0 := by norm_num [hi]
    simpa only [first,Knot.Valid,hl,hu] using And.intro pass pass
  intro u
  have hw (x : E) :
      price p u 0 0 b g x = 2*remainder p u x + (2*bias p)*|charge pole x| -
        b*lift Q x - g*lift F x := by
    have h := mul_le_mul_of_nonneg_left
      (start_bound (abs_nonneg _) (abs_charge_le pole x)) (bias_pos hp).le
    have hr : 0 ≤ remainder p u x := by unfold remainder; exact le_max_right _ _
    have ht : 0 ≤ topFee p u x - b*lift Q x - g*lift F x := by
      unfold topFee b g lift
      linarith only [h,hr]
    rw [price,lower,upper,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,sub_zero,
        max_eq_left hr,max_eq_left ht,topFee]
    ring
  have ha := (remainder_int p u).const_mul (2:ℝ)
  have he := (int_charge pole).abs.const_mul (2*bias p)
  unfold average
  simp_rw [hw]
  erw [integral_sub ((ha.add he).sub (meanQ.int.const_mul b)) (meanF.int.const_mul g),
       integral_sub (ha.add he) (meanQ.int.const_mul b),integral_add ha he,
       integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
       remainder_total hp hq,meanQ.totalEq,meanF.totalEq]
  change (2*((1-bias p)*total pole) + 2*bias p*total pole - b*(2*total pole*1) -
    g*(2*total pole*0))/(2*total pole)+0^2 ≤ _
  have hz := total_pos pole
  field_simp
  linarith

#print axioms start
end
end N18.Coupled
