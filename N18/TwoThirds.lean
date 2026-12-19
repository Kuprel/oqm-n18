import N18.Interval1
import N18.Interval2
import N18.Interval3
import N18.Interval4
import N18.Projective
import N18.ThreeQuarters

/-!
# One-bit simulation from two thirds upwards

The four certificates cover the bias c = 2p - 1 from 333333/1000000 to
1/2 inclusive. Above this we use the existing analytic proof. The slight
rounding down of the left endpoint includes p = 2/3 exactly.
-/
namespace N18
open Quadrature.Exact.Certificate

theorem upper_range {p : ℝ} (h : 1333333/2000000 ≤ p) (hq : p < 1) :
    OneBit p := by
  have hp : 1/2 < p := by linarith
  by_cases ht : 3/4 ≤ p
  · exact three_quarters ht hq
  have hl : 333333/1000000 ≤ bias p := by unfold bias; linarith
  have hu : bias p ≤ 500000/1000000 := by unfold bias; linarith
  rcases le_total (bias p) (350000/1000000) with h₁ | h₁
  · exact interval4 hp hq hl h₁
  rcases le_total (bias p) (375000/1000000) with h₂ | h₂
  · exact interval3 hp hq h₁ h₂
  rcases le_total (bias p) (410000/1000000) with h₃ | h₃
  · exact interval2 hp hq h₂ h₃
  · exact interval1 hp hq h₃ hu

theorem two_thirds {p : ℝ} (h : 2/3 ≤ p) (hq : p < 1) : OneBit p :=
  upper_range (by linarith) hq

/-- One common probability law for all finite-outcome projective settings. -/
theorem two_thirds_projective {p : ℝ} (h : 2/3 ≤ p) (hq : p < 1) :
    Quantum.ProjectiveOneBit p :=
  Quantum.all_projective (by linarith) hq.le (two_thirds h hq)

#print axioms two_thirds_projective
end N18
