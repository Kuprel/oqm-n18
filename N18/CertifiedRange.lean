import N18.TwoThirds
import N18.Interval5
import N18.Interval6
import N18.Interval7

/-!
# Exact one-bit simulation for 13/20 ≤ p < 1

The additional certificates cover the bias 2p - 1 from 3/10 through
333333/1000000. They meet the previous range at its exact lower endpoint.
-/
namespace N18
open Quadrature.Exact.Certificate

theorem certified_range {p : ℝ} (h : 13/20 ≤ p) (hq : p < 1) :
    OneBit p := by
  have hp : 1/2 < p := by linarith
  have hl : 300000/1000000 ≤ bias p := by unfold bias; linarith
  rcases le_total (bias p) (310000/1000000) with h₁ | h₁
  · exact interval7 hp hq hl h₁
  rcases le_total (bias p) (320000/1000000) with h₂ | h₂
  · exact interval6 hp hq h₁ h₂
  rcases le_total (bias p) (333333/1000000) with h₃ | h₃
  · exact interval5 hp hq h₂ h₃
  · exact upper_range (by unfold bias at h₃; linarith) hq

/-- One shared probability law for all finite-outcome projective measurements. -/
theorem certified_projective {p : ℝ} (h : 13/20 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (certified_range h hq)

/-- The exact residual problem after applying the certificates. -/
theorem question_iff_remaining :
    Question ↔ ∀ p : ℝ, 1/2 < p → p < 13/20 → OneBit p := by
  constructor
  · exact fun h p hp hq => h p hp (by linarith)
  intro h p hp hq
  rcases lt_or_ge p (13/20) with hl | hl
  · exact h p hp hl
  · exact certified_range hl hq

/-- A negative resolution is equivalent to one finite separating score. -/
theorem not_question_iff_witness :
    ¬ Question ↔ ∃ p : ℝ, 1/2 < p ∧ p < 13/20 ∧
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
        (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) ∧
        L < ∑ i, w i * (t i).target p := by
  rw [question_iff_remaining]
  simp only [oneBit_iff_bellBound, BellBound, not_forall, not_le, exists_prop]

#print axioms certified_range
#print axioms certified_projective
#print axioms not_question_iff_witness
end N18
