import N18.Extension.Data

/-!
# Integer comparisons on 265000/1000000 ≤ 2p - 1 ≤ 280000/1000000

Each endpoint test is split into blocks of rows for the kernel.
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem knot2_1 :
    checkGrid angles64 latitude102 custom2 22000 154596 1500 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles64 latitude102 custom2 22000 154596 1500 band2.hi band2.k₁ band2.s₁ = true := by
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
    decide +kernel

theorem knot2_2 :
    checkGrid angles32 latitude52 direction28 27000 188000 11480 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles32 latitude52 direction28 27000 188000 11480 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    refine rows 3 (by decide +kernel) ?_
    decide +kernel

theorem knot2_3 :
    checkGrid angles32 latitude32 direction22 100000 240000 60600 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles32 latitude32 direction22 100000 240000 60600 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  all_goals
    unfold checkGrid
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    refine rows 5 (by decide +kernel) ?_
    decide +kernel

theorem knot2_4 :
    checkGrid angles8 latitude16 direction14 240000 370000 74490 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude16 direction14 240000 370000 74490 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_5 :
    checkGrid angles8 latitude10 direction9 400000 505000 73880 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude10 direction9 400000 505000 73880 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_6 :
    checkGrid angles8 latitude8 direction8 560000 610000 62900 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude8 direction8 560000 610000 62900 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_7 :
    checkGrid angles8 latitude8 direction8 700000 700000 51610 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude8 direction8 700000 700000 51610 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_8 :
    checkGrid angles8 latitude12 latitude10 760000 765000 48130 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 760000 765000 48130 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_9 :
    checkGrid angles8 latitude12 latitude10 840000 840000 29510 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 840000 840000 29510 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_10 :
    checkGrid angles8 latitude12 latitude10 890000 890000 20930 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 890000 890000 20930 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_11 :
    checkGrid angles8 latitude16 latitude14 920000 925000 14510 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude16 latitude14 920000 925000 14510 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

theorem knot2_12 :
    checkGrid angles8 latitude12 latitude10 940000 940000 4060 band2.lo band2.k₀ band2.s₀ = true ∧
    checkGrid angles8 latitude12 latitude10 940000 940000 4060 band2.hi band2.k₁ band2.s₁ = true := by
  constructor
  · decide +kernel
  · decide +kernel

#print axioms knot2_1
end
end N18.Extension
