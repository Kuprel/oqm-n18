import N18.Coupled.Laws

/-! # Pointwise bounds that make the joint law nonnegative -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section
variable {L Z c : ℝ}

theorem ramp_eq (t : ℝ) (h : t*L ≤ Z) : kink t L Z = Z-t*L :=
  max_eq_left (sub_nonneg.mpr h)
theorem ramp_zero (t : ℝ) (h : Z ≤ t*L) : kink t L Z = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem Q_nonneg (hz : 0 ≤ Z) (hl : Z ≤ L) : 0 ≤ Q L Z := by
  unfold Q kink
  rcases le_total Z (0.228*L) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith

theorem N_nonneg (hc : 0.2 ≤ c) (hz : 0 ≤ Z) : 0 ≤ N c L Z := by
  unfold N kink
  have hm := le_max_left (Z-0.228*L) 0
  exact add_nonneg (mul_nonneg (by norm_num) (by linarith))
    (mul_nonneg (sub_nonneg.mpr hc) hz)

theorem F_bounds (hz : 0 ≤ Z) (hl : Z ≤ L) :
    -(1/4) * Q L Z ≤ F L Z ∧ F L Z ≤ Q L Z := by
  have hq := Q_nonneg hz hl
  unfold F
  rcases le_total Z (0.287*L) with h|h
  · rw [ramp_zero _ h, ramp_zero _ (by linarith : Z ≤ 0.327*L)]
    constructor <;> linarith
  unfold Q
  rw [ramp_eq _ h, ramp_eq _ (by linarith : 0.228*L ≤ Z)]
  rcases le_total Z (0.327*L) with k|k
  · rw [ramp_zero _ k]
    constructor <;> linarith
  rw [ramp_eq _ k]
  constructor <;> linarith

theorem H_bounds (hz : 0 ≤ Z) (hl : Z ≤ L) :
    -0.4*L ≤ H L Z ∧ H L Z ≤ 0.72*L := by
  unfold H
  rcases le_total Z (0.2*L) with h|h
  · rw [ramp_zero _ h,ramp_zero 0.4 (by linarith),ramp_zero 0.6 (by linarith),
      ramp_zero 0.8 (by linarith)]
    constructor <;> linarith
  rw [ramp_eq _ h]
  rcases le_total Z (0.4*L) with k|k
  · rw [ramp_zero _ k,ramp_zero 0.6 (by linarith),ramp_zero 0.8 (by linarith)]
    constructor <;> linarith
  rw [ramp_eq _ k]
  rcases le_total Z (0.6*L) with t|t
  · rw [ramp_zero _ t,ramp_zero 0.8 (by linarith)]
    constructor <;> linarith
  rw [ramp_eq _ t]
  rcases le_total Z (0.8*L) with u|u
  · rw [ramp_zero _ u]
    constructor <;> linarith
  rw [ramp_eq _ u]
  constructor <;> linarith

theorem S_bounds (hc : c ≤ 1/4) (hz : 0 ≤ Z) (hl : Z ≤ L) :
    0 ≤ S c L Z + H L Z ∧ 0 ≤ S c L Z - (1/4)*H L Z := by
  have ht : 0 ≤ kink 0.5 L Z := le_max_right _ _
  obtain ⟨hm,hp⟩ := H_bounds hz hl
  unfold S
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc hz]

#print axioms F_bounds
#print axioms S_bounds
end
end N18.Coupled
