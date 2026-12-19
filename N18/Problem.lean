import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-!
# N18. Exact one-bit simulation of a partially entangled qubit pair

A nontrivial qubit projective measurement is specified by a unit Bloch vector.
Its two outcomes are encoded by Booleans, with true representing +1. Alice's
output and her one-bit message see her direction and the shared seed. Bob sees
his direction, the seed and the message. All randomness can be included in the
seed. Only one probability space is allowed per state, even if the measurements
range over the entire sphere.
-/

namespace N18
open MeasureTheory
noncomputable section

structure Direction where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1

def sign (a : Bool) : ℝ := if a then 1 else -1

/-- The state has amplitudes √p on 00 and √(1-p) on 11. -/
def correlation (p : ℝ) (u v : Direction) : ℝ :=
  u.z * v.z + 2 * Real.sqrt p * Real.sqrt (1-p) * (u.x * v.x - u.y * v.y)

def born (p : ℝ) (u v : Direction) (a b : Bool) : ℝ :=
  (1 + sign a * (2*p-1) * u.z + sign b * (2*p-1) * v.z +
      sign a * sign b * correlation p u v) / 4

/-- A shared seed is sampled independently of the two input directions. -/
structure Strategy (Ω : Type) where
  alice : Ω → Direction → Bool
  message : Ω → Direction → Bool
  bob : Ω → Bool → Direction → Bool

def Strategy.outcome {Ω : Type} (f : Strategy Ω) (u v : Direction) (ω : Ω) : Bool × Bool :=
  (f.alice ω u, f.bob ω (f.message ω u) v)

/-- Exact pointwise law. The use of Boolean outputs keeps all trials. -/
def Simulates (p : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Strategy Ω) : Prop :=
  (∀ u, Measurable fun ω => f.alice ω u) ∧
  (∀ u, Measurable fun ω => f.message ω u) ∧
  (∀ m v, Measurable fun ω => f.bob ω m v) ∧
  ∀ u v a b, μ.real {ω | f.outcome u v ω = (a,b)} = born p u v a b

def OneBit (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (f : Strategy Ω), Simulates p μ f

def Question : Prop := ∀ p : ℝ, 1/2 < p → p < 1 → OneBit p

end
end N18
