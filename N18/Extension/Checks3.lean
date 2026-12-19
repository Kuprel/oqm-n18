import N18.Extension.Data

/-!
# Integer comparisons on 255000/1000000 ≤ 2p - 1 ≤ 265000/1000000

Each endpoint test is split into blocks of rows for the kernel.
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem knot3_1 :
    checkGrid angles128 latitude116 custom3 14000 144603 1500 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles128 latitude116 custom3 14000 144603 1500 band3.hi band3.k₁ band3.s₁ = true := by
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
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    decide +kernel

theorem knot3_2 :
    checkGrid angles64 latitude76 direction38 20000 174000 12890 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles64 latitude76 direction38 20000 174000 12890 band3.hi band3.k₁ band3.s₁ = true := by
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

theorem knot3_3 :
    checkGrid angles32 latitude32 direction22 100000 233000 57070 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles32 latitude32 direction22 100000 233000 57070 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    decide +kernel

theorem knot3_4 :
    checkGrid angles8 latitude16 direction14 220000 355000 64750 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude16 direction14 220000 355000 64750 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_5 :
    checkGrid angles8 latitude12 direction10 390000 480000 81110 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude12 direction10 390000 480000 81110 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_6 :
    checkGrid angles8 latitude10 direction9 570000 600000 67460 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 570000 600000 67460 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_7 :
    checkGrid angles8 latitude10 direction9 700000 700000 48330 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 700000 700000 48330 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_8 :
    checkGrid angles8 latitude12 latitude10 780000 780000 33950 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 780000 780000 33950 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_9 :
    checkGrid angles16 latitude14 latitude12 850000 850000 37390 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles16 latitude14 latitude12 850000 850000 37390 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_10 :
    checkGrid angles8 latitude16 latitude14 900000 900000 13350 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude16 latitude14 900000 900000 13350 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_11 :
    checkGrid angles16 latitude14 latitude12 930000 930000 19890 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles16 latitude14 latitude12 930000 930000 19890 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot3_12 :
    checkGrid angles8 latitude16 latitude14 958000 958000 8160 band3.lo band3.k₀ band3.s₀ = true ∧
    checkGrid angles8 latitude16 latitude14 958000 958000 8160 band3.hi band3.k₁ band3.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

#print axioms knot3_1
end
end N18.Extension
