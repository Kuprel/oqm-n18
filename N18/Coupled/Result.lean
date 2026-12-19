import N18.Extension.Result
import N18.Coupled.Band1
import N18.Coupled.Band2
import N18.Coupled.Band3
import N18.Coupled.Band4
import N18.Coupled.Band5

/-!
# Exact one-bit simulation of projective measurements for 3/5 ≤ p < 1

A coupled pair of offers covers 1/5 ≤ 2p-1 ≤ 1/4. The independent
offers, including the four corrected intervals, cover larger biases.
-/
namespace N18

theorem three_fifths {p : ℝ} (hp : 3/5 ≤ p) (hq : p < 1) : OneBit p := by
  have h : 1/2 < p := by linarith
  have h₀ : 200000/1000000 ≤ bias p := by unfold bias; linarith
  rcases le_total (bias p) (207500/1000000) with h₁ | h₁
  · exact Coupled.coupled1 h hq h₀ h₁
  rcases le_total (bias p) (216000/1000000) with h₂ | h₂
  · exact Coupled.coupled2 h hq h₁ h₂
  rcases le_total (bias p) (226000/1000000) with h₃ | h₃
  · exact Coupled.coupled3 h hq h₂ h₃
  rcases le_total (bias p) (237000/1000000) with h₄ | h₄
  · exact Coupled.coupled4 h hq h₃ h₄
  rcases le_total (bias p) (250000/1000000) with h₅ | h₅
  · exact Coupled.coupled5 h hq h₄ h₅
  exact five_eighths (by unfold bias at h₅; linarith) hq

/-- A single shared probability law and protocol work for every pair of
finite-outcome local projective measurements on this state. -/
theorem three_fifths_projective {p : ℝ} (hp : 3/5 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (three_fifths hp hq)

theorem question_iff_below_three_fifths :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 3/5 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (3/5) with hl | hl
  · exact h p hp hl
  · exact three_fifths hl hq

theorem not_question_iff_three_fifths_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 3/5 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_below_three_fifths]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

#print axioms three_fifths
#print axioms three_fifths_projective
#print axioms question_iff_below_three_fifths
#print axioms not_question_iff_three_fifths_witness
end N18
