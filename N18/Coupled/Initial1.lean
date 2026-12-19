import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 200000/1000000 ≤ 2p − 1 ≤ 207500/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs1_1 :
    rule256.test latitude215 direction1_1
        200000 979803 6000 ⟨0,1500⟩ 116560 ⟨0,28000⟩ 1312 = true ∧
    rule256.test latitude215 direction1_1
        200000 979803 6000 ⟨6000,0⟩ 116560 ⟨0,28000⟩ 1312 = true ∧
    rule256.test latitude215 direction1_1
        207500 978245 6000 ⟨0,1500⟩ 120931 ⟨0,29050⟩ 1312 = true ∧
    rule256.test latitude215 direction1_1
        207500 978245 6000 ⟨6000,0⟩ 120931 ⟨0,29050⟩ 1312 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    refine rows 7 (by decide +kernel) ?_
    decide +kernel

#print axioms costs1_1

end
end N18.Coupled
