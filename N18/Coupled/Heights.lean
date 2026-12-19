import N18.Coupled.Start
import N18.Extension.Tail

/-! # Upper bounds for the heights of two caps near the end of the cut interval -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

def roomN (L Z : ℝ) := Q L Z + N 0.2 L Z - L - 0.2*Z + 0.02*Extension.gap L Z
def roomS (L Z : ℝ) := S 0.2 L Z - L + 0.2*Z + 0.02*Extension.gap L Z
def heightN (L Z : ℝ) := N 0.25 L Z + 1.8*Q L Z - 0.08*F L Z - 125*roomN L Z
def heightS (k L Z : ℝ) := S 0.2 L Z - k*H L Z - 125*roomS L Z

/-- It suffices to bound the larger height and the sum of the heights. -/
def Heights (k j r L Z : ℝ) : Prop :=
  heightN L Z ≤ j*L ∧ heightS k L Z ≤ j*L ∧ heightN L Z + heightS k L Z ≤ (j+r)*L

private theorem gap_eq (L Z : ℝ) : Extension.gap L Z = L-Z/2-kink 0.5 L Z := by
  unfold Extension.gap kink
  rw [show 2*Z-L = 2*(Z-0.5*L) by ring,
    show max (2*(Z-0.5*L)) 0 = 2*max (Z-0.5*L) 0 by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]]
  ring

set_option maxHeartbeats 8500000 in
theorem cap_heights {L Z : ℝ} (hz : 0 ≤ Z) (hl : Z ≤ L) :
    0 ≤ roomN L Z ∧ 0 ≤ roomS L Z ∧
    Heights (-1) 1.61 0.75 L Z ∧ Heights 0.25 1.59 0.89 L Z := by
  unfold Heights heightN heightS roomN roomS F H Q S N
  rw [gap_eq]
  rcases le_total Z (0.2*L) with h0|h0
  · rw [ramp_zero _ h0,ramp_zero 0.228 (by linarith),ramp_zero 0.287 (by linarith),
        ramp_zero 0.327 (by linarith),ramp_zero 0.4 (by linarith),
        ramp_zero 0.5 (by linarith),ramp_zero 0.6 (by linarith),
        ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h0]
  rcases le_total Z (0.228*L) with h1|h1
  · rw [ramp_zero _ h1,ramp_zero 0.287 (by linarith),ramp_zero 0.327 (by linarith),
        ramp_zero 0.4 (by linarith),ramp_zero 0.5 (by linarith),
        ramp_zero 0.6 (by linarith),ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h1]
  rcases le_total Z (0.287*L) with h2|h2
  · rw [ramp_zero _ h2,ramp_zero 0.327 (by linarith),ramp_zero 0.4 (by linarith),
        ramp_zero 0.5 (by linarith),ramp_zero 0.6 (by linarith),
        ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h2]
  rcases le_total Z (0.327*L) with h3|h3
  · rw [ramp_zero _ h3,ramp_zero 0.4 (by linarith),ramp_zero 0.5 (by linarith),
        ramp_zero 0.6 (by linarith),ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h3]
  rcases le_total Z (0.4*L) with h4|h4
  · rw [ramp_zero _ h4,ramp_zero 0.5 (by linarith),ramp_zero 0.6 (by linarith),
        ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h4]
  rcases le_total Z (0.5*L) with h5|h5
  · rw [ramp_zero _ h5,ramp_zero 0.6 (by linarith),ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h5]
  rcases le_total Z (0.6*L) with h6|h6
  · rw [ramp_zero _ h6,ramp_zero 0.8 (by linarith)]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h6]
  rcases le_total Z (0.8*L) with h7|h7
  · rw [ramp_zero _ h7]
    refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith
  rw [ramp_eq _ h7]
  refine ⟨?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> linarith

#print axioms cap_heights
end
end N18.Coupled
