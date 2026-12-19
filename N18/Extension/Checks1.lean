import N18.Extension.Data

/-!
# Integer comparisons on 280000/1000000 ≤ 2p - 1 ≤ 300000/1000000

Each endpoint test is split into blocks of rows for the kernel.
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem knot1_1 :
    checkGrid angles64 latitude52 custom1 36000 170041 2000 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles64 latitude52 custom1 36000 170041 2000 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    decide +kernel

theorem knot1_2 :
    checkGrid angles32 latitude28 direction18 70000 220000 39460 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles32 latitude28 direction18 70000 220000 39460 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 6 (by decide +kernel) ?_
    refine rows 6 (by decide +kernel) ?_
    refine rows 6 (by decide +kernel) ?_
    decide +kernel

theorem knot1_3 :
    checkGrid angles8 latitude16 direction14 190000 310000 66280 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude16 direction14 190000 310000 66280 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_4 :
    checkGrid angles8 latitude10 direction9 330000 445000 71510 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 330000 445000 71510 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_5 :
    checkGrid angles8 latitude10 direction9 510000 580000 86660 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 510000 580000 86660 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_6 :
    checkGrid angles8 latitude8 direction8 700000 700000 67920 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude8 direction8 700000 700000 67920 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_7 :
    checkGrid angles8 latitude12 latitude10 730000 730000 68090 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 730000 730000 68090 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_8 :
    checkGrid angles8 latitude12 latitude10 840000 840000 45130 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 840000 840000 45130 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot1_9 :
    checkGrid angles8 latitude12 latitude10 910000 910000 28690 band1.lo band1.k₀ band1.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 910000 910000 28690 band1.hi band1.k₁ band1.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

#print axioms knot1_1
end
end N18.Extension
