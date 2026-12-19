import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 216000/1000000 ≤ 2p − 1 ≤ 226000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs3_1 :
    rule256.test latitude179 direction3_1
        216000 976406 6000 ⟨0,1500⟩ 125885 ⟨0,30240⟩ 1774 = true ∧
    rule256.test latitude179 direction3_1
        216000 976406 6000 ⟨6000,0⟩ 125885 ⟨0,30240⟩ 1774 = true ∧
    rule256.test latitude179 direction3_1
        226000 974144 6000 ⟨0,1500⟩ 131713 ⟨0,31640⟩ 1774 = true ∧
    rule256.test latitude179 direction3_1
        226000 974144 6000 ⟨6000,0⟩ 131713 ⟨0,31640⟩ 1774 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    refine rows 9 (by decide +kernel) ?_
    decide +kernel

#print axioms costs3_1

end
end N18.Coupled
