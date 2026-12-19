import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 226000/1000000 ≤ 2p − 1 ≤ 237000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs4_2 :
    rule256.test latitude125 direction4_2
        226000 974143 10000 ⟨0,2500⟩ 139660 ⟨0,26033⟩ 5723 = true ∧
    rule256.test latitude125 direction4_2
        226000 974143 10000 ⟨10000,0⟩ 139660 ⟨0,26033⟩ 5723 = true ∧
    rule256.test latitude125 direction4_2
        237000 971529 10000 ⟨0,2500⟩ 145417 ⟨0,26981⟩ 5723 = true ∧
    rule256.test latitude125 direction4_2
        237000 971529 10000 ⟨10000,0⟩ 145417 ⟨0,26981⟩ 5723 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 13 (by decide +kernel) ?_
    refine rows 13 (by decide +kernel) ?_
    refine rows 13 (by decide +kernel) ?_
    refine rows 13 (by decide +kernel) ?_
    refine rows 13 (by decide +kernel) ?_
    refine rows 13 (by decide +kernel) ?_
    decide +kernel

theorem costs4_3 :
    rule256.test latitude61 direction4_3
        226000 974143 22000 ⟨0,5500⟩ 153690 ⟨0,21908⟩ 9168 = true ∧
    rule256.test latitude61 direction4_3
        226000 974143 22000 ⟨22000,0⟩ 153690 ⟨0,21908⟩ 9168 = true ∧
    rule256.test latitude61 direction4_3
        237000 971529 22000 ⟨0,5500⟩ 159225 ⟨0,22976⟩ 9168 = true ∧
    rule256.test latitude61 direction4_3
        237000 971529 22000 ⟨22000,0⟩ 159225 ⟨0,22976⟩ 9168 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 25 (by decide +kernel) ?_
    decide +kernel

theorem costs4_4 :
    rule128.test latitude37 direction4_4
        226000 974143 50000 ⟨0,12500⟩ 171191 ⟨0,14663⟩ 17247 = true ∧
    rule128.test latitude37 direction4_4
        226000 974143 50000 ⟨50000,0⟩ 171191 ⟨0,14663⟩ 17247 = true ∧
    rule128.test latitude37 direction4_4
        237000 971529 50000 ⟨0,12500⟩ 176855 ⟨0,16232⟩ 17247 = true ∧
    rule128.test latitude37 direction4_4
        237000 971529 50000 ⟨50000,0⟩ 176855 ⟨0,16232⟩ 17247 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_5 :
    rule128.test latitude30 direction4_5
        226000 974143 80000 ⟨0,20000⟩ 194820 ⟨5710,0⟩ 19185 = true ∧
    rule128.test latitude30 direction4_5
        226000 974143 80000 ⟨80000,0⟩ 194820 ⟨5710,0⟩ 19185 = true ∧
    rule128.test latitude30 direction4_5
        237000 971529 80000 ⟨0,20000⟩ 199274 ⟨3299,0⟩ 19185 = true ∧
    rule128.test latitude30 direction4_5
        237000 971529 80000 ⟨80000,0⟩ 199274 ⟨3299,0⟩ 19185 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_6 :
    rule128.test latitude24 direction4_6
        226000 974143 115000 ⟨0,28750⟩ 223073 ⟨24855,0⟩ 24572 = true ∧
    rule128.test latitude24 direction4_6
        226000 974143 115000 ⟨115000,0⟩ 223073 ⟨24855,0⟩ 24572 = true ∧
    rule128.test latitude24 direction4_6
        237000 971529 115000 ⟨0,28750⟩ 229303 ⟨25219,0⟩ 24572 = true ∧
    rule128.test latitude24 direction4_6
        237000 971529 115000 ⟨115000,0⟩ 229303 ⟨25219,0⟩ 24572 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_7 :
    rule128.test latitude24 direction4_7
        226000 974143 155000 ⟨0,38750⟩ 276404 ⟨34125,0⟩ 25623 = true ∧
    rule128.test latitude24 direction4_7
        226000 974143 155000 ⟨155000,0⟩ 276404 ⟨34125,0⟩ 25623 = true ∧
    rule128.test latitude24 direction4_7
        237000 971529 155000 ⟨0,38750⟩ 279653 ⟨34837,0⟩ 25623 = true ∧
    rule128.test latitude24 direction4_7
        237000 971529 155000 ⟨155000,0⟩ 279653 ⟨34837,0⟩ 25623 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_8 :
    rule128.test latitude39 direction4_8
        226000 974143 200000 ⟨0,50000⟩ 323292 ⟨45443,0⟩ 26021 = true ∧
    rule128.test latitude39 direction4_8
        226000 974143 200000 ⟨200000,0⟩ 323292 ⟨45443,0⟩ 26021 = true ∧
    rule128.test latitude39 direction4_8
        237000 971529 200000 ⟨0,50000⟩ 326733 ⟨46153,0⟩ 26021 = true ∧
    rule128.test latitude39 direction4_8
        237000 971529 200000 ⟨200000,0⟩ 326733 ⟨46153,0⟩ 26021 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_9 :
    rule128.test latitude33 direction4_9
        226000 974143 245000 ⟨0,61250⟩ 385655 ⟨48685,0⟩ 26728 = true ∧
    rule128.test latitude33 direction4_9
        226000 974143 245000 ⟨188750,0⟩ 385655 ⟨48685,0⟩ 26728 = true ∧
    rule128.test latitude33 direction4_9
        237000 971529 245000 ⟨0,61250⟩ 388582 ⟨50808,0⟩ 26728 = true ∧
    rule128.test latitude33 direction4_9
        237000 971529 245000 ⟨188750,0⟩ 388582 ⟨50808,0⟩ 26728 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_10 :
    rule128.test latitude32 direction4_10
        226000 974143 290000 ⟨0,72500⟩ 436192 ⟨51271,0⟩ 20979 = true ∧
    rule128.test latitude32 direction4_10
        226000 974143 290000 ⟨177500,0⟩ 436192 ⟨51271,0⟩ 20979 = true ∧
    rule128.test latitude32 direction4_10
        237000 971529 290000 ⟨0,72500⟩ 439699 ⟨53883,0⟩ 20979 = true ∧
    rule128.test latitude32 direction4_10
        237000 971529 290000 ⟨177500,0⟩ 439699 ⟨53883,0⟩ 20979 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_11 :
    rule128.test latitude31 direction4_11
        226000 974143 330000 ⟨0,82500⟩ 477807 ⟨49442,0⟩ 20609 = true ∧
    rule128.test latitude31 direction4_11
        226000 974143 330000 ⟨167500,0⟩ 477807 ⟨49442,0⟩ 20609 = true ∧
    rule128.test latitude31 direction4_11
        237000 971529 330000 ⟨0,82500⟩ 481558 ⟨52533,0⟩ 20609 = true ∧
    rule128.test latitude31 direction4_11
        237000 971529 330000 ⟨167500,0⟩ 481558 ⟨52533,0⟩ 20609 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_12 :
    rule128.test latitude28 direction4_12
        226000 974143 370000 ⟨0,92500⟩ 512455 ⟨33305,0⟩ 23729 = true ∧
    rule128.test latitude28 direction4_12
        226000 974143 370000 ⟨157500,0⟩ 512455 ⟨33305,0⟩ 23729 = true ∧
    rule128.test latitude28 direction4_12
        237000 971529 370000 ⟨0,92500⟩ 525809 ⟨36422,0⟩ 23729 = true ∧
    rule128.test latitude28 direction4_12
        237000 971529 370000 ⟨157500,0⟩ 525809 ⟨36422,0⟩ 23729 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_13 :
    rule128.test latitude31 direction4_13
        226000 974143 415000 ⟨0,103750⟩ 552217 ⟨2429,0⟩ 22824 = true ∧
    rule128.test latitude31 direction4_13
        226000 974143 415000 ⟨146250,0⟩ 552217 ⟨2429,0⟩ 22824 = true ∧
    rule128.test latitude31 direction4_13
        237000 971529 415000 ⟨0,103750⟩ 559211 ⟨18772,0⟩ 22824 = true ∧
    rule128.test latitude31 direction4_13
        237000 971529 415000 ⟨146250,0⟩ 559211 ⟨18772,0⟩ 22824 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_14 :
    rule128.test latitude30 direction4_14
        226000 974143 465000 ⟨0,116250⟩ 589562 ⟨0,16858⟩ 23483 = true ∧
    rule128.test latitude30 direction4_14
        226000 974143 465000 ⟨133750,0⟩ 589562 ⟨0,16858⟩ 23483 = true ∧
    rule128.test latitude30 direction4_14
        237000 971529 465000 ⟨0,116250⟩ 596108 ⟨0,2142⟩ 23483 = true ∧
    rule128.test latitude30 direction4_14
        237000 971529 465000 ⟨133750,0⟩ 596108 ⟨0,2142⟩ 23483 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_15 :
    rule128.test latitude26 direction4_15
        226000 974143 520000 ⟨0,130000⟩ 628962 ⟨0,33520⟩ 25473 = true ∧
    rule128.test latitude26 direction4_15
        226000 974143 520000 ⟨120000,0⟩ 628962 ⟨0,33520⟩ 25473 = true ∧
    rule128.test latitude26 direction4_15
        237000 971529 520000 ⟨0,130000⟩ 634978 ⟨0,20517⟩ 25473 = true ∧
    rule128.test latitude26 direction4_15
        237000 971529 520000 ⟨120000,0⟩ 634978 ⟨0,20517⟩ 25473 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_16 :
    rule128.test latitude18 direction4_16
        226000 974143 585000 ⟨0,146250⟩ 672831 ⟨0,46004⟩ 31669 = true ∧
    rule128.test latitude18 direction4_16
        226000 974143 585000 ⟨103750,0⟩ 672831 ⟨0,46004⟩ 31669 = true ∧
    rule128.test latitude18 direction4_16
        237000 971529 585000 ⟨0,146250⟩ 680137 ⟨0,37978⟩ 31669 = true ∧
    rule128.test latitude18 direction4_16
        237000 971529 585000 ⟨103750,0⟩ 680137 ⟨0,37978⟩ 31669 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_17 :
    rule128.test latitude17 direction4_17
        226000 974143 680000 ⟨0,170000⟩ 724962 ⟨0,45682⟩ 43234 = true ∧
    rule128.test latitude17 direction4_17
        226000 974143 680000 ⟨80000,0⟩ 724962 ⟨0,45682⟩ 43234 = true ∧
    rule128.test latitude17 direction4_17
        237000 971529 680000 ⟨0,170000⟩ 737022 ⟨0,45620⟩ 43234 = true ∧
    rule128.test latitude17 direction4_17
        237000 971529 680000 ⟨80000,0⟩ 737022 ⟨0,45620⟩ 43234 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_18 :
    rule128.test latitude13 direction4_18
        226000 974143 800000 ⟨0,200000⟩ 784902 ⟨0,34419⟩ 41456 = true ∧
    rule128.test latitude13 direction4_18
        226000 974143 800000 ⟨50000,0⟩ 784902 ⟨0,34419⟩ 41456 = true ∧
    rule128.test latitude13 direction4_18
        237000 971529 800000 ⟨0,200000⟩ 795706 ⟨0,34023⟩ 41456 = true ∧
    rule128.test latitude13 direction4_18
        237000 971529 800000 ⟨50000,0⟩ 795706 ⟨0,34023⟩ 41456 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_19 :
    rule128.test latitude16 direction4_19
        226000 974143 885000 ⟨0,115000⟩ 841740 ⟨0,20712⟩ 36509 = true ∧
    rule128.test latitude16 direction4_19
        226000 974143 885000 ⟨28750,0⟩ 841740 ⟨0,20712⟩ 36509 = true ∧
    rule128.test latitude16 direction4_19
        237000 971529 885000 ⟨0,115000⟩ 846691 ⟨0,20285⟩ 36509 = true ∧
    rule128.test latitude16 direction4_19
        237000 971529 885000 ⟨28750,0⟩ 846691 ⟨0,20285⟩ 36509 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_20 :
    rule128.test latitude13 direction4_20
        226000 974143 940000 ⟨0,60000⟩ 902419 ⟨0,12178⟩ 25752 = true ∧
    rule128.test latitude13 direction4_20
        226000 974143 940000 ⟨15000,0⟩ 902419 ⟨0,12178⟩ 25752 = true ∧
    rule128.test latitude13 direction4_20
        237000 971529 940000 ⟨0,60000⟩ 904199 ⟨0,11930⟩ 25752 = true ∧
    rule128.test latitude13 direction4_20
        237000 971529 940000 ⟨15000,0⟩ 904199 ⟨0,11930⟩ 25752 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_21 :
    rule128.test latitude15 direction4_21
        226000 974143 974000 ⟨0,26000⟩ 947561 ⟨0,1490⟩ 18272 = true ∧
    rule128.test latitude15 direction4_21
        226000 974143 974000 ⟨6500,0⟩ 947561 ⟨0,1490⟩ 18272 = true ∧
    rule128.test latitude15 direction4_21
        237000 971529 974000 ⟨0,26000⟩ 948833 ⟨0,1101⟩ 18272 = true ∧
    rule128.test latitude15 direction4_21
        237000 971529 974000 ⟨6500,0⟩ 948833 ⟨0,1101⟩ 18272 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs4_22 :
    rule128.test latitude17 direction4_22
        226000 974143 992000 ⟨0,8000⟩ 977074 ⟨2,0⟩ 5843 = true ∧
    rule128.test latitude17 direction4_22
        226000 974143 992000 ⟨2000,0⟩ 977074 ⟨2,0⟩ 5843 = true ∧
    rule128.test latitude17 direction4_22
        237000 971529 992000 ⟨0,8000⟩ 976349 ⟨0,0⟩ 5843 = true ∧
    rule128.test latitude17 direction4_22
        237000 971529 992000 ⟨2000,0⟩ 976349 ⟨0,0⟩ 5843 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

#print axioms costs4_22

end
end N18.Coupled
