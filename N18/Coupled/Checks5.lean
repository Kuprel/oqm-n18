import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 237000/1000000 ≤ 2p − 1 ≤ 250000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs5_2 :
    rule256.test latitude111 direction5_2
        237000 971531 11000 ⟨0,2750⟩ 146645 ⟨0,26639⟩ 6650 = true ∧
    rule256.test latitude111 direction5_2
        237000 971531 11000 ⟨11000,0⟩ 146645 ⟨0,26639⟩ 6650 = true ∧
    rule256.test latitude111 direction5_2
        250000 968272 11000 ⟨0,2750⟩ 153426 ⟨0,27705⟩ 6650 = true ∧
    rule256.test latitude111 direction5_2
        250000 968272 11000 ⟨11000,0⟩ 153426 ⟨0,27705⟩ 6650 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 14 (by decide +kernel) ?_
    refine rows 14 (by decide +kernel) ?_
    refine rows 14 (by decide +kernel) ?_
    refine rows 14 (by decide +kernel) ?_
    refine rows 14 (by decide +kernel) ?_
    decide +kernel

theorem costs5_3 :
    rule256.test latitude55 direction5_3
        237000 971531 24000 ⟨0,6000⟩ 162553 ⟨0,21513⟩ 10236 = true ∧
    rule256.test latitude55 direction5_3
        237000 971531 24000 ⟨24000,0⟩ 162553 ⟨0,21513⟩ 10236 = true ∧
    rule256.test latitude55 direction5_3
        250000 968272 24000 ⟨0,6000⟩ 168660 ⟨0,22915⟩ 10236 = true ∧
    rule256.test latitude55 direction5_3
        250000 968272 24000 ⟨24000,0⟩ 168660 ⟨0,22915⟩ 10236 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 27 (by decide +kernel) ?_
    decide +kernel

theorem costs5_4 :
    rule128.test latitude38 direction5_4
        237000 971531 60000 ⟨0,15000⟩ 182186 ⟨0,12788⟩ 22831 = true ∧
    rule128.test latitude38 direction5_4
        237000 971531 60000 ⟨60000,0⟩ 182186 ⟨0,12788⟩ 22831 = true ∧
    rule128.test latitude38 direction5_4
        250000 968272 60000 ⟨0,15000⟩ 189281 ⟨0,13877⟩ 22831 = true ∧
    rule128.test latitude38 direction5_4
        250000 968272 60000 ⟨60000,0⟩ 189281 ⟨0,13877⟩ 22831 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_5 :
    rule128.test latitude30 direction5_5
        237000 971531 96000 ⟨0,24000⟩ 219395 ⟨21392,0⟩ 28507 = true ∧
    rule128.test latitude30 direction5_5
        237000 971531 96000 ⟨96000,0⟩ 219395 ⟨21392,0⟩ 28507 = true ∧
    rule128.test latitude30 direction5_5
        250000 968272 96000 ⟨0,24000⟩ 226511 ⟨21659,0⟩ 28507 = true ∧
    rule128.test latitude30 direction5_5
        250000 968272 96000 ⟨96000,0⟩ 226511 ⟨21659,0⟩ 28507 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_6 :
    rule128.test latitude27 direction5_6
        237000 971531 150000 ⟨0,37500⟩ 272828 ⟨33594,0⟩ 31933 = true ∧
    rule128.test latitude27 direction5_6
        237000 971531 150000 ⟨150000,0⟩ 272828 ⟨33594,0⟩ 31933 = true ∧
    rule128.test latitude27 direction5_6
        250000 968272 150000 ⟨0,37500⟩ 276568 ⟨34511,0⟩ 31933 = true ∧
    rule128.test latitude27 direction5_6
        250000 968272 150000 ⟨150000,0⟩ 276568 ⟨34511,0⟩ 31933 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_7 :
    rule128.test latitude25 direction5_7
        237000 971531 200000 ⟨0,50000⟩ 326733 ⟨46153,0⟩ 26973 = true ∧
    rule128.test latitude25 direction5_7
        237000 971531 200000 ⟨200000,0⟩ 326733 ⟨46153,0⟩ 26973 = true ∧
    rule128.test latitude25 direction5_7
        250000 968272 200000 ⟨0,50000⟩ 333143 ⟨46699,0⟩ 26973 = true ∧
    rule128.test latitude25 direction5_7
        250000 968272 200000 ⟨200000,0⟩ 333143 ⟨46699,0⟩ 26973 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_8 :
    rule128.test latitude27 direction5_8
        237000 971531 245000 ⟨0,61250⟩ 388582 ⟨50808,0⟩ 26071 = true ∧
    rule128.test latitude27 direction5_8
        237000 971531 245000 ⟨188750,0⟩ 388582 ⟨50808,0⟩ 26071 = true ∧
    rule128.test latitude27 direction5_8
        250000 968272 245000 ⟨0,61250⟩ 391999 ⟨53499,0⟩ 26071 = true ∧
    rule128.test latitude27 direction5_8
        250000 968272 245000 ⟨188750,0⟩ 391999 ⟨53499,0⟩ 26071 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_9 :
    rule128.test latitude30 direction5_9
        237000 971531 290000 ⟨0,72500⟩ 439699 ⟨53883,0⟩ 22251 = true ∧
    rule128.test latitude30 direction5_9
        237000 971531 290000 ⟨177500,0⟩ 439699 ⟨53883,0⟩ 22251 = true ∧
    rule128.test latitude30 direction5_9
        250000 968272 290000 ⟨0,72500⟩ 444065 ⟨57076,0⟩ 22251 = true ∧
    rule128.test latitude30 direction5_9
        250000 968272 290000 ⟨177500,0⟩ 444065 ⟨57076,0⟩ 22251 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_10 :
    rule128.test latitude29 direction5_10
        237000 971531 335000 ⟨0,83750⟩ 487204 ⟨51691,0⟩ 24424 = true ∧
    rule128.test latitude29 direction5_10
        237000 971531 335000 ⟨166250,0⟩ 487204 ⟨51691,0⟩ 24424 = true ∧
    rule128.test latitude29 direction5_10
        250000 968272 335000 ⟨0,83750⟩ 491750 ⟨55484,0⟩ 24424 = true ∧
    rule128.test latitude29 direction5_10
        250000 968272 335000 ⟨166250,0⟩ 491750 ⟨55484,0⟩ 24424 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_11 :
    rule128.test latitude23 direction5_11
        237000 971531 375000 ⟨0,93750⟩ 530346 ⟨32638,0⟩ 19481 = true ∧
    rule128.test latitude23 direction5_11
        237000 971531 375000 ⟨156250,0⟩ 530346 ⟨32638,0⟩ 19481 = true ∧
    rule128.test latitude23 direction5_11
        250000 968272 375000 ⟨0,93750⟩ 537666 ⟨48092,0⟩ 19481 = true ∧
    rule128.test latitude23 direction5_11
        250000 968272 375000 ⟨156250,0⟩ 537666 ⟨48092,0⟩ 19481 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_12 :
    rule128.test latitude31 direction5_12
        237000 971531 420000 ⟨0,105000⟩ 563634 ⟨15056,0⟩ 21789 = true ∧
    rule128.test latitude31 direction5_12
        237000 971531 420000 ⟨145000,0⟩ 563634 ⟨15056,0⟩ 21789 = true ∧
    rule128.test latitude31 direction5_12
        250000 968272 420000 ⟨0,105000⟩ 571901 ⟨34358,0⟩ 21789 = true ∧
    rule128.test latitude31 direction5_12
        250000 968272 420000 ⟨145000,0⟩ 571901 ⟨34358,0⟩ 21789 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_13 :
    rule128.test latitude29 direction5_13
        237000 971531 470000 ⟨0,117500⟩ 600457 ⟨0,5575⟩ 24068 = true ∧
    rule128.test latitude29 direction5_13
        237000 971531 470000 ⟨132500,0⟩ 600457 ⟨0,5575⟩ 24068 = true ∧
    rule128.test latitude29 direction5_13
        250000 968272 470000 ⟨0,117500⟩ 608208 ⟨11882,0⟩ 24068 = true ∧
    rule128.test latitude29 direction5_13
        250000 968272 470000 ⟨132500,0⟩ 608208 ⟨11882,0⟩ 24068 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_14 :
    rule128.test latitude25 direction5_14
        237000 971531 530000 ⟨0,132500⟩ 641840 ⟨0,23199⟩ 28560 = true ∧
    rule128.test latitude25 direction5_14
        237000 971531 530000 ⟨117500,0⟩ 641840 ⟨0,23199⟩ 28560 = true ∧
    rule128.test latitude25 direction5_14
        250000 968272 530000 ⟨0,132500⟩ 648901 ⟨0,7906⟩ 28560 = true ∧
    rule128.test latitude25 direction5_14
        250000 968272 530000 ⟨117500,0⟩ 648901 ⟨0,7906⟩ 28560 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_15 :
    rule128.test latitude17 direction5_15
        237000 971531 600000 ⟨0,150000⟩ 691174 ⟨0,42418⟩ 33562 = true ∧
    rule128.test latitude17 direction5_15
        237000 971531 600000 ⟨100000,0⟩ 691174 ⟨0,42418⟩ 33562 = true ∧
    rule128.test latitude17 direction5_15
        250000 968272 600000 ⟨0,150000⟩ 697341 ⟨0,29724⟩ 33562 = true ∧
    rule128.test latitude17 direction5_15
        250000 968272 600000 ⟨100000,0⟩ 697341 ⟨0,29724⟩ 33562 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_16 :
    rule128.test latitude13 direction5_16
        237000 971531 690000 ⟨0,172500⟩ 742115 ⟨0,45071⟩ 40471 = true ∧
    rule128.test latitude13 direction5_16
        237000 971531 690000 ⟨77500,0⟩ 742115 ⟨0,45071⟩ 40471 = true ∧
    rule128.test latitude13 direction5_16
        250000 968272 690000 ⟨0,172500⟩ 754801 ⟨0,43062⟩ 40471 = true ∧
    rule128.test latitude13 direction5_16
        250000 968272 690000 ⟨77500,0⟩ 754801 ⟨0,43062⟩ 40471 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_17 :
    rule128.test latitude11 direction5_17
        237000 971531 800000 ⟨0,200000⟩ 795706 ⟨0,34023⟩ 39515 = true ∧
    rule128.test latitude11 direction5_17
        237000 971531 800000 ⟨50000,0⟩ 795706 ⟨0,34023⟩ 39515 = true ∧
    rule128.test latitude11 direction5_17
        250000 968272 800000 ⟨0,200000⟩ 808871 ⟨0,33530⟩ 39515 = true ∧
    rule128.test latitude11 direction5_17
        250000 968272 800000 ⟨50000,0⟩ 808871 ⟨0,33530⟩ 39515 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_18 :
    rule128.test latitude11 direction5_18
        237000 971531 885000 ⟨0,115000⟩ 846691 ⟨0,20285⟩ 35168 = true ∧
    rule128.test latitude11 direction5_18
        237000 971531 885000 ⟨28750,0⟩ 846691 ⟨0,20285⟩ 35168 = true ∧
    rule128.test latitude11 direction5_18
        250000 968272 885000 ⟨0,115000⟩ 858945 ⟨0,19759⟩ 35168 = true ∧
    rule128.test latitude11 direction5_18
        250000 968272 885000 ⟨28750,0⟩ 858945 ⟨0,19759⟩ 35168 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_19 :
    rule128.test latitude11 direction5_19
        237000 971531 940000 ⟨0,60000⟩ 904199 ⟨0,11930⟩ 25259 = true ∧
    rule128.test latitude11 direction5_19
        237000 971531 940000 ⟨15000,0⟩ 904199 ⟨0,11930⟩ 25259 = true ∧
    rule128.test latitude11 direction5_19
        250000 968272 940000 ⟨0,60000⟩ 904887 ⟨0,10015⟩ 25259 = true ∧
    rule128.test latitude11 direction5_19
        250000 968272 940000 ⟨15000,0⟩ 904887 ⟨0,10015⟩ 25259 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_20 :
    rule128.test latitude11 direction5_20
        237000 971531 974000 ⟨0,26000⟩ 948833 ⟨0,1101⟩ 18323 = true ∧
    rule128.test latitude11 direction5_20
        237000 971531 974000 ⟨6500,0⟩ 948833 ⟨0,1101⟩ 18323 = true ∧
    rule128.test latitude11 direction5_20
        250000 968272 974000 ⟨0,26000⟩ 951534 ⟨0,949⟩ 18323 = true ∧
    rule128.test latitude11 direction5_20
        250000 968272 974000 ⟨6500,0⟩ 951534 ⟨0,949⟩ 18323 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs5_21 :
    rule128.test latitude16 direction5_21
        237000 971531 992000 ⟨0,8000⟩ 976349 ⟨0,0⟩ 5292 = true ∧
    rule128.test latitude16 direction5_21
        237000 971531 992000 ⟨2000,0⟩ 976349 ⟨0,0⟩ 5292 = true ∧
    rule128.test latitude16 direction5_21
        250000 968272 992000 ⟨0,8000⟩ 973344 ⟨0,0⟩ 5292 = true ∧
    rule128.test latitude16 direction5_21
        250000 968272 992000 ⟨2000,0⟩ 973344 ⟨0,0⟩ 5292 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

#print axioms costs5_21

end
end N18.Coupled
