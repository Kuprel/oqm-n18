import N18.Extension.Data

/-!
# Integer comparisons on 250000/1000000 ≤ 2p - 1 ≤ 255000/1000000

Each endpoint test is split into blocks of rows for the kernel.
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem knot4_1 :
    checkGrid angles128 latitude135 custom4 11500 139702 1500 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles128 latitude135 custom4 11500 139702 1500 band4.hi band4.k₁ band4.s₁ = true := by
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
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    refine rows 1 (by decide +kernel) ?_
    decide +kernel

theorem knot4_2 :
    checkGrid angles64 latitude98 direction46 17000 168000 11000 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles64 latitude98 direction46 17000 168000 11000 band4.hi band4.k₁ band4.s₁ = true := by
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

theorem knot4_3 :
    checkGrid angles32 latitude32 direction22 90000 218000 49480 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles32 latitude32 direction22 90000 218000 49480 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    decide +kernel

theorem knot4_4 :
    checkGrid angles8 latitude16 direction14 210000 310000 55860 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude16 direction14 210000 310000 55860 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_5 :
    checkGrid angles8 latitude12 direction10 320000 435000 62670 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude12 direction10 320000 435000 62670 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_6 :
    checkGrid angles8 latitude10 direction9 480000 540000 68270 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 480000 540000 68270 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_7 :
    checkGrid angles8 latitude8 direction8 610000 635000 48080 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude8 direction8 610000 635000 48080 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_8 :
    checkGrid angles8 latitude8 direction8 700000 700000 28420 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude8 direction8 700000 700000 28420 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_9 :
    checkGrid angles8 latitude16 latitude14 760000 760000 42970 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude16 latitude14 760000 760000 42970 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_10 :
    checkGrid angles16 latitude14 latitude12 830000 830000 35750 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles16 latitude14 latitude12 830000 830000 35750 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_11 :
    checkGrid angles8 latitude16 latitude14 880000 880000 17130 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles8 latitude16 latitude14 880000 880000 17130 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_12 :
    checkGrid angles16 latitude16 latitude14 915000 915000 21800 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles16 latitude16 latitude14 915000 915000 21800 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_13 :
    checkGrid angles16 latitude16 latitude14 950000 950000 14350 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles16 latitude16 latitude14 950000 950000 14350 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot4_14 :
    checkGrid angles16 latitude14 latitude12 967000 967000 6330 band4.lo band4.k₀ band4.s₀ = true ∧
    checkGrid angles16 latitude14 latitude12 967000 967000 6330 band4.hi band4.k₁ band4.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

#print axioms knot4_1
end
end N18.Extension
