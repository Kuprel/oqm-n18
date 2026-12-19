import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 200000/1000000 ≤ 2p − 1 ≤ 207500/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs1_2 :
    rule256.test latitude156 direction1_2
        200000 979803 9000 ⟨0,2250⟩ 124402 ⟨0,24064⟩ 4667 = true ∧
    rule256.test latitude156 direction1_2
        200000 979803 9000 ⟨9000,0⟩ 124402 ⟨0,24064⟩ 4667 = true ∧
    rule256.test latitude156 direction1_2
        207500 978245 9000 ⟨0,2250⟩ 128382 ⟨0,24789⟩ 4667 = true ∧
    rule256.test latitude156 direction1_2
        207500 978245 9000 ⟨9000,0⟩ 128382 ⟨0,24789⟩ 4667 = true := by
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

theorem costs1_3 :
    rule256.test latitude87 direction1_3
        200000 979803 20000 ⟨0,5000⟩ 138268 ⟨0,19977⟩ 9546 = true ∧
    rule256.test latitude87 direction1_3
        200000 979803 20000 ⟨20000,0⟩ 138268 ⟨0,19977⟩ 9546 = true ∧
    rule256.test latitude87 direction1_3
        207500 978245 20000 ⟨0,5000⟩ 142432 ⟨0,20617⟩ 9546 = true ∧
    rule256.test latitude87 direction1_3
        207500 978245 20000 ⟨20000,0⟩ 142432 ⟨0,20617⟩ 9546 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 18 (by decide +kernel) ?_
    refine rows 18 (by decide +kernel) ?_
    refine rows 18 (by decide +kernel) ?_
    decide +kernel

theorem costs1_4 :
    rule128.test latitude43 direction1_4
        200000 979803 46000 ⟨0,11500⟩ 154747 ⟨0,12806⟩ 15424 = true ∧
    rule128.test latitude43 direction1_4
        200000 979803 46000 ⟨46000,0⟩ 154747 ⟨0,12806⟩ 15424 = true ∧
    rule128.test latitude43 direction1_4
        207500 978245 46000 ⟨0,11500⟩ 158364 ⟨0,14396⟩ 15424 = true ∧
    rule128.test latitude43 direction1_4
        207500 978245 46000 ⟨46000,0⟩ 158364 ⟨0,14396⟩ 15424 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 34 (by decide +kernel) ?_
    decide +kernel

theorem costs1_5 :
    rule128.test latitude35 direction1_5
        200000 979803 72000 ⟨0,18000⟩ 176362 ⟨5202,0⟩ 17262 = true ∧
    rule128.test latitude35 direction1_5
        200000 979803 72000 ⟨72000,0⟩ 176362 ⟨5202,0⟩ 17262 = true ∧
    rule128.test latitude35 direction1_5
        207500 978245 72000 ⟨0,18000⟩ 179516 ⟨3450,0⟩ 17262 = true ∧
    rule128.test latitude35 direction1_5
        207500 978245 72000 ⟨72000,0⟩ 179516 ⟨3450,0⟩ 17262 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_6 :
    rule128.test latitude27 direction1_6
        200000 979803 105000 ⟨0,26250⟩ 203021 ⟨22034,0⟩ 23314 = true ∧
    rule128.test latitude27 direction1_6
        200000 979803 105000 ⟨105000,0⟩ 203021 ⟨22034,0⟩ 23314 = true ∧
    rule128.test latitude27 direction1_6
        207500 978245 105000 ⟨0,26250⟩ 207424 ⟨22260,0⟩ 23314 = true ∧
    rule128.test latitude27 direction1_6
        207500 978245 105000 ⟨105000,0⟩ 207424 ⟨22260,0⟩ 23314 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_7 :
    rule128.test latitude16 direction1_7
        200000 979803 140000 ⟨0,35000⟩ 246349 ⟨29008,0⟩ 18688 = true ∧
    rule128.test latitude16 direction1_7
        200000 979803 140000 ⟨140000,0⟩ 246349 ⟨29008,0⟩ 18688 = true ∧
    rule128.test latitude16 direction1_7
        207500 978245 140000 ⟨0,35000⟩ 250202 ⟨29221,0⟩ 18688 = true ∧
    rule128.test latitude16 direction1_7
        207500 978245 140000 ⟨140000,0⟩ 250202 ⟨29221,0⟩ 18688 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_8 :
    rule128.test latitude30 direction1_8
        200000 979803 170000 ⟨0,42500⟩ 283888 ⟨36663,0⟩ 18898 = true ∧
    rule128.test latitude30 direction1_8
        200000 979803 170000 ⟨170000,0⟩ 283888 ⟨36663,0⟩ 18898 = true ∧
    rule128.test latitude30 direction1_8
        207500 978245 170000 ⟨0,42500⟩ 286143 ⟨37125,0⟩ 18898 = true ∧
    rule128.test latitude30 direction1_8
        207500 978245 170000 ⟨170000,0⟩ 286143 ⟨37125,0⟩ 18898 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_9 :
    rule128.test latitude43 direction1_9
        200000 979803 200000 ⟨0,50000⟩ 325952 ⟨42255,0⟩ 19120 = true ∧
    rule128.test latitude43 direction1_9
        200000 979803 200000 ⟨200000,0⟩ 325952 ⟨42255,0⟩ 19120 = true ∧
    rule128.test latitude43 direction1_9
        207500 978245 200000 ⟨0,50000⟩ 324016 ⟨43341,0⟩ 19120 = true ∧
    rule128.test latitude43 direction1_9
        207500 978245 200000 ⟨200000,0⟩ 324016 ⟨43341,0⟩ 19120 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_10 :
    rule128.test latitude32 direction1_10
        200000 979803 235000 ⟨0,58750⟩ 362090 ⟨44845,0⟩ 19688 = true ∧
    rule128.test latitude32 direction1_10
        200000 979803 235000 ⟨191250,0⟩ 362090 ⟨44845,0⟩ 19688 = true ∧
    rule128.test latitude32 direction1_10
        207500 978245 235000 ⟨0,58750⟩ 367340 ⟨44855,0⟩ 19688 = true ∧
    rule128.test latitude32 direction1_10
        207500 978245 235000 ⟨191250,0⟩ 367340 ⟨44855,0⟩ 19688 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_11 :
    rule128.test latitude43 direction1_11
        200000 979803 270000 ⟨0,67500⟩ 408885 ⟨43995,0⟩ 20918 = true ∧
    rule128.test latitude43 direction1_11
        200000 979803 270000 ⟨182500,0⟩ 408885 ⟨43995,0⟩ 20918 = true ∧
    rule128.test latitude43 direction1_11
        207500 978245 270000 ⟨0,67500⟩ 412487 ⟨44959,0⟩ 20918 = true ∧
    rule128.test latitude43 direction1_11
        207500 978245 270000 ⟨182500,0⟩ 412487 ⟨44959,0⟩ 20918 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_12 :
    rule128.test latitude41 direction1_12
        200000 979803 305000 ⟨0,76250⟩ 440972 ⟨42728,0⟩ 14384 = true ∧
    rule128.test latitude41 direction1_12
        200000 979803 305000 ⟨173750,0⟩ 440972 ⟨42728,0⟩ 14384 = true ∧
    rule128.test latitude41 direction1_12
        207500 978245 305000 ⟨0,76250⟩ 448132 ⟨45251,0⟩ 14384 = true ∧
    rule128.test latitude41 direction1_12
        207500 978245 305000 ⟨173750,0⟩ 448132 ⟨45251,0⟩ 14384 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_13 :
    rule128.test latitude44 direction1_13
        200000 979803 335000 ⟨0,83750⟩ 462707 ⟨31915,0⟩ 14287 = true ∧
    rule128.test latitude44 direction1_13
        200000 979803 335000 ⟨166250,0⟩ 462707 ⟨31915,0⟩ 14287 = true ∧
    rule128.test latitude44 direction1_13
        207500 978245 335000 ⟨0,83750⟩ 470999 ⟨34654,0⟩ 14287 = true ∧
    rule128.test latitude44 direction1_13
        207500 978245 335000 ⟨166250,0⟩ 470999 ⟨34654,0⟩ 14287 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_14 :
    rule128.test latitude35 direction1_14
        200000 979803 365000 ⟨0,91250⟩ 484518 ⟨19310,0⟩ 13280 = true ∧
    rule128.test latitude35 direction1_14
        200000 979803 365000 ⟨158750,0⟩ 484518 ⟨19310,0⟩ 13280 = true ∧
    rule128.test latitude35 direction1_14
        207500 978245 365000 ⟨0,91250⟩ 491581 ⟨23122,0⟩ 13280 = true ∧
    rule128.test latitude35 direction1_14
        207500 978245 365000 ⟨158750,0⟩ 491581 ⟨23122,0⟩ 13280 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_15 :
    rule128.test latitude38 direction1_15
        200000 979803 395000 ⟨0,98750⟩ 507869 ⟨2874,0⟩ 17613 = true ∧
    rule128.test latitude38 direction1_15
        200000 979803 395000 ⟨151250,0⟩ 507869 ⟨2874,0⟩ 17613 = true ∧
    rule128.test latitude38 direction1_15
        207500 978245 395000 ⟨0,98750⟩ 517676 ⟨767,0⟩ 17613 = true ∧
    rule128.test latitude38 direction1_15
        207500 978245 395000 ⟨151250,0⟩ 517676 ⟨767,0⟩ 17613 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_16 :
    rule128.test latitude38 direction1_16
        200000 979803 430000 ⟨0,107500⟩ 537200 ⟨0,15192⟩ 17052 = true ∧
    rule128.test latitude38 direction1_16
        200000 979803 430000 ⟨142500,0⟩ 537200 ⟨0,15192⟩ 17052 = true ∧
    rule128.test latitude38 direction1_16
        207500 978245 430000 ⟨0,107500⟩ 547040 ⟨0,17730⟩ 17052 = true ∧
    rule128.test latitude38 direction1_16
        207500 978245 430000 ⟨142500,0⟩ 547040 ⟨0,17730⟩ 17052 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_17 :
    rule128.test latitude29 direction1_17
        200000 979803 465000 ⟨0,116250⟩ 564863 ⟨0,29678⟩ 16668 = true ∧
    rule128.test latitude29 direction1_17
        200000 979803 465000 ⟨133750,0⟩ 564863 ⟨0,29678⟩ 16668 = true ∧
    rule128.test latitude29 direction1_17
        207500 978245 465000 ⟨0,116250⟩ 573808 ⟨0,30432⟩ 16668 = true ∧
    rule128.test latitude29 direction1_17
        207500 978245 465000 ⟨133750,0⟩ 573808 ⟨0,30432⟩ 16668 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_18 :
    rule128.test latitude32 direction1_18
        200000 979803 510000 ⟨0,127500⟩ 595907 ⟨0,38239⟩ 22295 = true ∧
    rule128.test latitude32 direction1_18
        200000 979803 510000 ⟨122500,0⟩ 595907 ⟨0,38239⟩ 22295 = true ∧
    rule128.test latitude32 direction1_18
        207500 978245 510000 ⟨0,127500⟩ 604349 ⟨0,38391⟩ 22295 = true ∧
    rule128.test latitude32 direction1_18
        207500 978245 510000 ⟨122500,0⟩ 604349 ⟨0,38391⟩ 22295 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_19 :
    rule128.test latitude23 direction1_19
        200000 979803 565000 ⟨0,141250⟩ 631529 ⟨0,44053⟩ 22952 = true ∧
    rule128.test latitude23 direction1_19
        200000 979803 565000 ⟨108750,0⟩ 631529 ⟨0,44053⟩ 22952 = true ∧
    rule128.test latitude23 direction1_19
        207500 978245 565000 ⟨0,141250⟩ 639750 ⟨0,44266⟩ 22952 = true ∧
    rule128.test latitude23 direction1_19
        207500 978245 565000 ⟨108750,0⟩ 639750 ⟨0,44266⟩ 22952 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_20 :
    rule128.test latitude19 direction1_20
        200000 979803 630000 ⟨0,157500⟩ 670168 ⟨0,46582⟩ 28345 = true ∧
    rule128.test latitude19 direction1_20
        200000 979803 630000 ⟨92500,0⟩ 670168 ⟨0,46582⟩ 28345 = true ∧
    rule128.test latitude19 direction1_20
        207500 978245 630000 ⟨0,157500⟩ 678025 ⟨0,46674⟩ 28345 = true ∧
    rule128.test latitude19 direction1_20
        207500 978245 630000 ⟨92500,0⟩ 678025 ⟨0,46674⟩ 28345 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_21 :
    rule128.test latitude17 direction1_21
        200000 979803 715000 ⟨0,178750⟩ 716566 ⟨0,43836⟩ 34128 = true ∧
    rule128.test latitude17 direction1_21
        200000 979803 715000 ⟨71250,0⟩ 716566 ⟨0,43836⟩ 34128 = true ∧
    rule128.test latitude17 direction1_21
        207500 978245 715000 ⟨0,178750⟩ 723947 ⟨0,43758⟩ 34128 = true ∧
    rule128.test latitude17 direction1_21
        207500 978245 715000 ⟨71250,0⟩ 723947 ⟨0,43758⟩ 34128 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_22 :
    rule128.test latitude19 direction1_22
        200000 979803 800000 ⟨0,200000⟩ 760719 ⟨0,35282⟩ 26515 = true ∧
    rule128.test latitude19 direction1_22
        200000 979803 800000 ⟨50000,0⟩ 760719 ⟨0,35282⟩ 26515 = true ∧
    rule128.test latitude19 direction1_22
        207500 978245 800000 ⟨0,200000⟩ 767485 ⟨0,35044⟩ 26515 = true ∧
    rule128.test latitude19 direction1_22
        207500 978245 800000 ⟨50000,0⟩ 767485 ⟨0,35044⟩ 26515 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_23 :
    rule128.test latitude18 direction1_23
        200000 979803 845000 ⟨0,155000⟩ 804331 ⟨0,28376⟩ 21755 = true ∧
    rule128.test latitude18 direction1_23
        200000 979803 845000 ⟨38750,0⟩ 804331 ⟨0,28376⟩ 21755 = true ∧
    rule128.test latitude18 direction1_23
        207500 978245 845000 ⟨0,155000⟩ 803601 ⟨0,28121⟩ 21755 = true ∧
    rule128.test latitude18 direction1_23
        207500 978245 845000 ⟨38750,0⟩ 803601 ⟨0,28121⟩ 21755 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_24 :
    rule128.test latitude21 direction1_24
        200000 979803 880000 ⟨0,120000⟩ 840170 ⟨0,22513⟩ 18145 = true ∧
    rule128.test latitude21 direction1_24
        200000 979803 880000 ⟨30000,0⟩ 840170 ⟨0,22513⟩ 18145 = true ∧
    rule128.test latitude21 direction1_24
        207500 978245 880000 ⟨0,120000⟩ 839210 ⟨0,22253⟩ 18145 = true ∧
    rule128.test latitude21 direction1_24
        207500 978245 880000 ⟨30000,0⟩ 839210 ⟨0,22253⟩ 18145 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_25 :
    rule128.test latitude19 direction1_25
        200000 979803 910000 ⟨0,90000⟩ 872467 ⟨0,17331⟩ 15407 = true ∧
    rule128.test latitude19 direction1_25
        200000 979803 910000 ⟨22500,0⟩ 872467 ⟨0,17331⟩ 15407 = true ∧
    rule128.test latitude19 direction1_25
        207500 978245 910000 ⟨0,90000⟩ 871302 ⟨0,17088⟩ 15407 = true ∧
    rule128.test latitude19 direction1_25
        207500 978245 910000 ⟨22500,0⟩ 871302 ⟨0,17088⟩ 15407 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_26 :
    rule128.test latitude23 direction1_26
        200000 979803 935000 ⟨0,65000⟩ 901400 ⟨0,13460⟩ 13813 = true ∧
    rule128.test latitude23 direction1_26
        200000 979803 935000 ⟨16250,0⟩ 901400 ⟨0,13460⟩ 13813 = true ∧
    rule128.test latitude23 direction1_26
        207500 978245 935000 ⟨0,65000⟩ 900058 ⟨0,13287⟩ 13813 = true ∧
    rule128.test latitude23 direction1_26
        207500 978245 935000 ⟨16250,0⟩ 900058 ⟨0,13287⟩ 13813 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_27 :
    rule128.test latitude22 direction1_27
        200000 979803 956000 ⟨0,44000⟩ 927631 ⟨0,10855⟩ 11208 = true ∧
    rule128.test latitude22 direction1_27
        200000 979803 956000 ⟨11000,0⟩ 927631 ⟨0,10855⟩ 11208 = true ∧
    rule128.test latitude22 direction1_27
        207500 978245 956000 ⟨0,44000⟩ 926090 ⟨0,10719⟩ 11208 = true ∧
    rule128.test latitude22 direction1_27
        207500 978245 956000 ⟨11000,0⟩ 926090 ⟨0,10719⟩ 11208 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_28 :
    rule128.test latitude27 direction1_28
        200000 979803 972000 ⟨0,28000⟩ 950732 ⟨0,8099⟩ 9166 = true ∧
    rule128.test latitude27 direction1_28
        200000 979803 972000 ⟨7000,0⟩ 950732 ⟨0,8099⟩ 9166 = true ∧
    rule128.test latitude27 direction1_28
        207500 978245 972000 ⟨0,28000⟩ 947606 ⟨0,6297⟩ 9166 = true ∧
    rule128.test latitude27 direction1_28
        207500 978245 972000 ⟨7000,0⟩ 947606 ⟨0,6297⟩ 9166 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_29 :
    rule128.test latitude18 direction1_29
        200000 979803 984000 ⟨0,16000⟩ 966035 ⟨0,1454⟩ 7281 = true ∧
    rule128.test latitude18 direction1_29
        200000 979803 984000 ⟨4000,0⟩ 966035 ⟨0,1454⟩ 7281 = true ∧
    rule128.test latitude18 direction1_29
        207500 978245 984000 ⟨0,16000⟩ 964298 ⟨0,730⟩ 7281 = true ∧
    rule128.test latitude18 direction1_29
        207500 978245 984000 ⟨4000,0⟩ 964298 ⟨0,730⟩ 7281 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs1_30 :
    rule128.test latitude27 direction1_30
        200000 979803 992000 ⟨0,8000⟩ 979122 ⟨1367,0⟩ 4269 = true ∧
    rule128.test latitude27 direction1_30
        200000 979803 992000 ⟨2000,0⟩ 979122 ⟨1367,0⟩ 4269 = true ∧
    rule128.test latitude27 direction1_30
        207500 978245 992000 ⟨0,8000⟩ 979632 ⟨172,0⟩ 4269 = true ∧
    rule128.test latitude27 direction1_30
        207500 978245 992000 ⟨2000,0⟩ 979632 ⟨172,0⟩ 4269 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

#print axioms costs1_30

end
end N18.Coupled
