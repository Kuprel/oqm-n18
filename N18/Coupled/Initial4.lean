import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 226000/1000000 ≤ 2p − 1 ≤ 237000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs4_1 :
    rule256.test latitude164 direction4_1
        226000 974143 6000 ⟨0,1500⟩ 131713 ⟨0,31640⟩ 1766 = true ∧
    rule256.test latitude164 direction4_1
        226000 974143 6000 ⟨6000,0⟩ 131713 ⟨0,31640⟩ 1766 = true ∧
    rule256.test latitude164 direction4_1
        237000 971529 6000 ⟨0,1500⟩ 138124 ⟨0,33180⟩ 1766 = true ∧
    rule256.test latitude164 direction4_1
        237000 971529 6000 ⟨6000,0⟩ 138124 ⟨0,33180⟩ 1766 = true := by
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
    refine rows 10 (by decide +kernel) ?_
    decide +kernel

#print axioms costs4_1

end
end N18.Coupled
