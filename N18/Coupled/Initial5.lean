import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 237000/1000000 ≤ 2p − 1 ≤ 250000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs5_1 :
    rule256.test latitude150 direction5_1
        237000 971531 6000 ⟨0,1500⟩ 138124 ⟨0,33180⟩ 2136 = true ∧
    rule256.test latitude150 direction5_1
        237000 971531 6000 ⟨6000,0⟩ 138124 ⟨0,33180⟩ 2136 = true ∧
    rule256.test latitude150 direction5_1
        250000 968272 6000 ⟨0,1500⟩ 145700 ⟨0,35000⟩ 2136 = true ∧
    rule256.test latitude150 direction5_1
        250000 968272 6000 ⟨6000,0⟩ 145700 ⟨0,35000⟩ 2136 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    refine rows 10 (by decide +kernel) ?_
    decide +kernel

#print axioms costs5_1

end
end N18.Coupled
