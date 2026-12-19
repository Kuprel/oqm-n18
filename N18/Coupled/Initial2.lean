import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 207500/1000000 ≤ 2p − 1 ≤ 216000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs2_1 :
    rule256.test latitude196 direction2_1
        207500 978245 6000 ⟨0,1500⟩ 120931 ⟨0,29050⟩ 1770 = true ∧
    rule256.test latitude196 direction2_1
        207500 978245 6000 ⟨6000,0⟩ 120931 ⟨0,29050⟩ 1770 = true ∧
    rule256.test latitude196 direction2_1
        216000 976406 6000 ⟨0,1500⟩ 125885 ⟨0,30240⟩ 1770 = true ∧
    rule256.test latitude196 direction2_1
        216000 976406 6000 ⟨6000,0⟩ 125885 ⟨0,30240⟩ 1770 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    refine rows 8 (by decide +kernel) ?_
    decide +kernel

#print axioms costs2_1

end
end N18.Coupled
