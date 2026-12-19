import N18.CertifiedRange
import N18.Extension.Band1
import N18.Extension.Band2
import N18.Extension.Band3
import N18.Extension.Band4

/-!
# One bit for local projective measurements on 5/8 ≤ p < 1

The corrected offers cover 1/4 ≤ 2p-1 ≤ 3/10. The seven original
certificates and the analytic proof cover 3/10 ≤ 2p-1 < 1.
-/

namespace N18

theorem five_eighths {p : ℝ} (hp : 5/8 ≤ p) (hq : p < 1) : OneBit p := by
  have h : 1/2 < p := by linarith
  have hl : 250000/1000000 ≤ bias p := by unfold bias; linarith
  rcases le_total (bias p) (255000/1000000) with h₁ | h₁
  · exact Extension.extend4 h hq hl h₁
  rcases le_total (bias p) (265000/1000000) with h₂ | h₂
  · exact Extension.extend3 h hq h₁ h₂
  rcases le_total (bias p) (280000/1000000) with h₃ | h₃
  · exact Extension.extend2 h hq h₂ h₃
  rcases le_total (bias p) (300000/1000000) with h₄ | h₄
  · exact Extension.extend1 h hq h₃ h₄
  exact certified_range (by unfold bias at h₄; linarith) hq

/-- A single shared probability law and protocol work for every pair of
finite-outcome local projective measurements on this state. -/
theorem five_eighths_projective {p : ℝ} (hp : 5/8 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (five_eighths hp hq)

theorem question_iff_below_five_eighths :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 5/8 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (5/8) with hl | hl
  · exact h p hp hl
  · exact five_eighths hl hq

theorem not_question_iff_five_eighths_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 5/8 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_below_five_eighths]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

#print axioms five_eighths
#print axioms five_eighths_projective
#print axioms question_iff_below_five_eighths
#print axioms not_question_iff_five_eighths_witness
end N18
