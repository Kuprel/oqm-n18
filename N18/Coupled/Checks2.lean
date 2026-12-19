import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 207500/1000000 ≤ 2p − 1 ≤ 216000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs2_2 :
    rule256.test latitude138 direction2_2
        207500 978245 10000 ⟨0,2500⟩ 129764 ⟨0,24370⟩ 5613 = true ∧
    rule256.test latitude138 direction2_2
        207500 978245 10000 ⟨10000,0⟩ 129764 ⟨0,24370⟩ 5613 = true ∧
    rule256.test latitude138 direction2_2
        216000 976406 10000 ⟨0,2500⟩ 134087 ⟨0,25273⟩ 5613 = true ∧
    rule256.test latitude138 direction2_2
        216000 976406 10000 ⟨10000,0⟩ 134087 ⟨0,25273⟩ 5613 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    refine rows 11 (by decide +kernel) ?_
    decide +kernel

theorem costs2_3 :
    rule256.test latitude68 direction2_3
        207500 978245 21000 ⟨0,5250⟩ 143247 ⟨0,20384⟩ 8686 = true ∧
    rule256.test latitude68 direction2_3
        207500 978245 21000 ⟨21000,0⟩ 143247 ⟨0,20384⟩ 8686 = true ∧
    rule256.test latitude68 direction2_3
        216000 976406 21000 ⟨0,5250⟩ 147539 ⟨0,21303⟩ 8686 = true ∧
    rule256.test latitude68 direction2_3
        216000 976406 21000 ⟨21000,0⟩ 147539 ⟨0,21303⟩ 8686 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 23 (by decide +kernel) ?_
    refine rows 23 (by decide +kernel) ?_
    decide +kernel

theorem costs2_4 :
    rule128.test latitude42 direction2_4
        207500 978245 46000 ⟨0,11500⟩ 158364 ⟨0,14396⟩ 14553 = true ∧
    rule128.test latitude42 direction2_4
        207500 978245 46000 ⟨46000,0⟩ 158364 ⟨0,14396⟩ 14553 = true ∧
    rule128.test latitude42 direction2_4
        216000 976406 46000 ⟨0,11500⟩ 162438 ⟨0,16177⟩ 14553 = true ∧
    rule128.test latitude42 direction2_4
        216000 976406 46000 ⟨46000,0⟩ 162438 ⟨0,16177⟩ 14553 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_5 :
    rule128.test latitude34 direction2_5
        207500 978245 72000 ⟨0,18000⟩ 179516 ⟨3450,0⟩ 17630 = true ∧
    rule128.test latitude34 direction2_5
        207500 978245 72000 ⟨72000,0⟩ 179516 ⟨3450,0⟩ 17630 = true ∧
    rule128.test latitude34 direction2_5
        216000 976406 72000 ⟨0,18000⟩ 183075 ⟨1420,0⟩ 17630 = true ∧
    rule128.test latitude34 direction2_5
        216000 976406 72000 ⟨72000,0⟩ 183075 ⟨1420,0⟩ 17630 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_6 :
    rule128.test latitude27 direction2_6
        207500 978245 105000 ⟨0,26250⟩ 207424 ⟨22260,0⟩ 23375 = true ∧
    rule128.test latitude27 direction2_6
        207500 978245 105000 ⟨105000,0⟩ 207424 ⟨22260,0⟩ 23375 = true ∧
    rule128.test latitude27 direction2_6
        216000 976406 105000 ⟨0,26250⟩ 212357 ⟨22519,0⟩ 23375 = true ∧
    rule128.test latitude27 direction2_6
        216000 976406 105000 ⟨105000,0⟩ 212357 ⟨22519,0⟩ 23375 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_7 :
    rule128.test latitude16 direction2_7
        207500 978245 140000 ⟨0,35000⟩ 250202 ⟨29221,0⟩ 18735 = true ∧
    rule128.test latitude16 direction2_7
        207500 978245 140000 ⟨140000,0⟩ 250202 ⟨29221,0⟩ 18735 = true ∧
    rule128.test latitude16 direction2_7
        216000 976406 140000 ⟨0,35000⟩ 252914 ⟨29729,0⟩ 18735 = true ∧
    rule128.test latitude16 direction2_7
        216000 976406 140000 ⟨140000,0⟩ 252914 ⟨29729,0⟩ 18735 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_8 :
    rule128.test latitude24 direction2_8
        207500 978245 170000 ⟨0,42500⟩ 286143 ⟨37125,0⟩ 20313 = true ∧
    rule128.test latitude24 direction2_8
        207500 978245 170000 ⟨170000,0⟩ 286143 ⟨37125,0⟩ 20313 = true ∧
    rule128.test latitude24 direction2_8
        216000 976406 170000 ⟨0,42500⟩ 288693 ⟨37673,0⟩ 20313 = true ∧
    rule128.test latitude24 direction2_8
        216000 976406 170000 ⟨170000,0⟩ 288693 ⟨37673,0⟩ 20313 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_9 :
    rule128.test latitude27 direction2_9
        207500 978245 200000 ⟨0,50000⟩ 324016 ⟨43341,0⟩ 16446 = true ∧
    rule128.test latitude27 direction2_9
        207500 978245 200000 ⟨200000,0⟩ 324016 ⟨43341,0⟩ 16446 = true ∧
    rule128.test latitude27 direction2_9
        216000 976406 200000 ⟨0,50000⟩ 320816 ⟨44733,0⟩ 16446 = true ∧
    rule128.test latitude27 direction2_9
        216000 976406 200000 ⟨200000,0⟩ 320816 ⟨44733,0⟩ 16446 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_10 :
    rule128.test latitude29 direction2_10
        207500 978245 230000 ⟨0,57500⟩ 359830 ⟨45075,0⟩ 20617 = true ∧
    rule128.test latitude29 direction2_10
        207500 978245 230000 ⟨192500,0⟩ 359830 ⟨45075,0⟩ 20617 = true ∧
    rule128.test latitude29 direction2_10
        216000 976406 230000 ⟨0,57500⟩ 366286 ⟨44889,0⟩ 20617 = true ∧
    rule128.test latitude29 direction2_10
        216000 976406 230000 ⟨192500,0⟩ 366286 ⟨44889,0⟩ 20617 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_11 :
    rule128.test latitude34 direction2_11
        207500 978245 265000 ⟨0,66250⟩ 405689 ⟨45700,0⟩ 19664 = true ∧
    rule128.test latitude34 direction2_11
        207500 978245 265000 ⟨183750,0⟩ 405689 ⟨45700,0⟩ 19664 = true ∧
    rule128.test latitude34 direction2_11
        216000 976406 265000 ⟨0,66250⟩ 408377 ⟨47649,0⟩ 19664 = true ∧
    rule128.test latitude34 direction2_11
        216000 976406 265000 ⟨183750,0⟩ 408377 ⟨47649,0⟩ 19664 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_12 :
    rule128.test latitude37 direction2_12
        207500 978245 300000 ⟨0,75000⟩ 441991 ⟨46396,0⟩ 16469 = true ∧
    rule128.test latitude37 direction2_12
        207500 978245 300000 ⟨175000,0⟩ 441991 ⟨46396,0⟩ 16469 = true ∧
    rule128.test latitude37 direction2_12
        216000 976406 300000 ⟨0,75000⟩ 445632 ⟨48207,0⟩ 16469 = true ∧
    rule128.test latitude37 direction2_12
        216000 976406 300000 ⟨175000,0⟩ 445632 ⟨48207,0⟩ 16469 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_13 :
    rule128.test latitude38 direction2_13
        207500 978245 335000 ⟨0,83750⟩ 470999 ⟨34654,0⟩ 17672 = true ∧
    rule128.test latitude38 direction2_13
        207500 978245 335000 ⟨166250,0⟩ 470999 ⟨34654,0⟩ 17672 = true ∧
    rule128.test latitude38 direction2_13
        216000 976406 335000 ⟨0,83750⟩ 476867 ⟨45540,0⟩ 17672 = true ∧
    rule128.test latitude38 direction2_13
        216000 976406 335000 ⟨166250,0⟩ 476867 ⟨45540,0⟩ 17672 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_14 :
    rule128.test latitude34 direction2_14
        207500 978245 375000 ⟨0,93750⟩ 499624 ⟨16779,0⟩ 19678 = true ∧
    rule128.test latitude34 direction2_14
        207500 978245 375000 ⟨156250,0⟩ 499624 ⟨16779,0⟩ 19678 = true ∧
    rule128.test latitude34 direction2_14
        216000 976406 375000 ⟨0,93750⟩ 506352 ⟨24125,0⟩ 19678 = true ∧
    rule128.test latitude34 direction2_14
        216000 976406 375000 ⟨156250,0⟩ 506352 ⟨24125,0⟩ 19678 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_15 :
    rule128.test latitude33 direction2_15
        207500 978245 410000 ⟨0,102500⟩ 530295 ⟨0,7137⟩ 20255 = true ∧
    rule128.test latitude33 direction2_15
        207500 978245 410000 ⟨147500,0⟩ 530295 ⟨0,7137⟩ 20255 = true ∧
    rule128.test latitude33 direction2_15
        216000 976406 410000 ⟨0,102500⟩ 541960 ⟨0,10187⟩ 20255 = true ∧
    rule128.test latitude33 direction2_15
        216000 976406 410000 ⟨147500,0⟩ 541960 ⟨0,10187⟩ 20255 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_16 :
    rule128.test latitude33 direction2_16
        207500 978245 450000 ⟨0,112500⟩ 562670 ⟨0,25737⟩ 18378 = true ∧
    rule128.test latitude33 direction2_16
        207500 978245 450000 ⟨137500,0⟩ 562670 ⟨0,25737⟩ 18378 = true ∧
    rule128.test latitude33 direction2_16
        216000 976406 450000 ⟨0,112500⟩ 572065 ⟨0,24109⟩ 18378 = true ∧
    rule128.test latitude33 direction2_16
        216000 976406 450000 ⟨137500,0⟩ 572065 ⟨0,24109⟩ 18378 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_17 :
    rule128.test latitude30 direction2_17
        207500 978245 495000 ⟨0,123750⟩ 594335 ⟨0,36063⟩ 21858 = true ∧
    rule128.test latitude30 direction2_17
        207500 978245 495000 ⟨126250,0⟩ 594335 ⟨0,36063⟩ 21858 = true ∧
    rule128.test latitude30 direction2_17
        216000 976406 495000 ⟨0,123750⟩ 604370 ⟨0,36439⟩ 21858 = true ∧
    rule128.test latitude30 direction2_17
        216000 976406 495000 ⟨126250,0⟩ 604370 ⟨0,36439⟩ 21858 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_18 :
    rule128.test latitude22 direction2_18
        207500 978245 550000 ⟨0,137500⟩ 630348 ⟨0,43027⟩ 23782 = true ∧
    rule128.test latitude22 direction2_18
        207500 978245 550000 ⟨112500,0⟩ 630348 ⟨0,43027⟩ 23782 = true ∧
    rule128.test latitude22 direction2_18
        216000 976406 550000 ⟨0,137500⟩ 640021 ⟨0,43282⟩ 23782 = true ∧
    rule128.test latitude22 direction2_18
        216000 976406 550000 ⟨112500,0⟩ 640021 ⟨0,43282⟩ 23782 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_19 :
    rule128.test latitude18 direction2_19
        207500 978245 620000 ⟨0,155000⟩ 672353 ⟨0,46577⟩ 31488 = true ∧
    rule128.test latitude18 direction2_19
        207500 978245 620000 ⟨95000,0⟩ 672353 ⟨0,46577⟩ 31488 = true ∧
    rule128.test latitude18 direction2_19
        216000 976406 620000 ⟨0,155000⟩ 681568 ⟨0,46710⟩ 31488 = true ∧
    rule128.test latitude18 direction2_19
        216000 976406 620000 ⟨95000,0⟩ 681568 ⟨0,46710⟩ 31488 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_20 :
    rule128.test latitude16 direction2_20
        207500 978245 710000 ⟨0,177500⟩ 721330 ⟨0,44087⟩ 35368 = true ∧
    rule128.test latitude16 direction2_20
        207500 978245 710000 ⟨72500,0⟩ 721330 ⟨0,44087⟩ 35368 = true ∧
    rule128.test latitude16 direction2_20
        216000 976406 710000 ⟨0,177500⟩ 729956 ⟨0,44008⟩ 35368 = true ∧
    rule128.test latitude16 direction2_20
        216000 976406 710000 ⟨72500,0⟩ 729956 ⟨0,44008⟩ 35368 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_21 :
    rule128.test latitude16 direction2_21
        207500 978245 800000 ⟨0,200000⟩ 767485 ⟨0,35044⟩ 28284 = true ∧
    rule128.test latitude16 direction2_21
        207500 978245 800000 ⟨50000,0⟩ 767485 ⟨0,35044⟩ 28284 = true ∧
    rule128.test latitude16 direction2_21
        216000 976406 800000 ⟨0,200000⟩ 775369 ⟨0,34763⟩ 28284 = true ∧
    rule128.test latitude16 direction2_21
        216000 976406 800000 ⟨50000,0⟩ 775369 ⟨0,34763⟩ 28284 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_22 :
    rule128.test latitude15 direction2_22
        207500 978245 855000 ⟨0,145000⟩ 813603 ⟨0,26483⟩ 26918 = true ∧
    rule128.test latitude15 direction2_22
        207500 978245 855000 ⟨36250,0⟩ 813603 ⟨0,26483⟩ 26918 = true ∧
    rule128.test latitude15 direction2_22
        216000 976406 855000 ⟨0,145000⟩ 812608 ⟨0,26179⟩ 26918 = true ∧
    rule128.test latitude15 direction2_22
        216000 976406 855000 ⟨36250,0⟩ 812608 ⟨0,26179⟩ 26918 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_23 :
    rule128.test latitude18 direction2_23
        207500 978245 900000 ⟨0,100000⟩ 860406 ⟨0,18795⟩ 23053 = true ∧
    rule128.test latitude18 direction2_23
        207500 978245 900000 ⟨25000,0⟩ 860406 ⟨0,18795⟩ 23053 = true ∧
    rule128.test latitude18 direction2_23
        216000 976406 900000 ⟨0,100000⟩ 859086 ⟨0,18499⟩ 23053 = true ∧
    rule128.test latitude18 direction2_23
        216000 976406 900000 ⟨25000,0⟩ 859086 ⟨0,18499⟩ 23053 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_24 :
    rule128.test latitude18 direction2_24
        207500 978245 935000 ⟨0,65000⟩ 900058 ⟨0,13287⟩ 18255 = true ∧
    rule128.test latitude18 direction2_24
        207500 978245 935000 ⟨16250,0⟩ 900058 ⟨0,13287⟩ 18255 = true ∧
    rule128.test latitude18 direction2_24
        216000 976406 935000 ⟨0,65000⟩ 898452 ⟨0,13081⟩ 18255 = true ∧
    rule128.test latitude18 direction2_24
        216000 976406 935000 ⟨16250,0⟩ 898452 ⟨0,13081⟩ 18255 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_25 :
    rule128.test latitude18 direction2_25
        207500 978245 962000 ⟨0,38000⟩ 934716 ⟨0,10031⟩ 14309 = true ∧
    rule128.test latitude18 direction2_25
        207500 978245 962000 ⟨9500,0⟩ 934716 ⟨0,10031⟩ 14309 = true ∧
    rule128.test latitude18 direction2_25
        216000 976406 962000 ⟨0,38000⟩ 933570 ⟨0,9745⟩ 14309 = true ∧
    rule128.test latitude18 direction2_25
        216000 976406 962000 ⟨9500,0⟩ 933570 ⟨0,9745⟩ 14309 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_26 :
    rule128.test latitude17 direction2_26
        207500 978245 980000 ⟨0,20000⟩ 958080 ⟨0,1492⟩ 10902 = true ∧
    rule128.test latitude17 direction2_26
        207500 978245 980000 ⟨5000,0⟩ 958080 ⟨0,1492⟩ 10902 = true ∧
    rule128.test latitude17 direction2_26
        216000 976406 980000 ⟨0,20000⟩ 959853 ⟨0,1505⟩ 10902 = true ∧
    rule128.test latitude17 direction2_26
        216000 976406 980000 ⟨5000,0⟩ 959853 ⟨0,1505⟩ 10902 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs2_27 :
    rule128.test latitude21 direction2_27
        207500 978245 992000 ⟨0,8000⟩ 979632 ⟨172,0⟩ 5795 = true ∧
    rule128.test latitude21 direction2_27
        207500 978245 992000 ⟨2000,0⟩ 979632 ⟨172,0⟩ 5795 = true ∧
    rule128.test latitude21 direction2_27
        216000 976406 992000 ⟨0,8000⟩ 979485 ⟨72,0⟩ 5795 = true ∧
    rule128.test latitude21 direction2_27
        216000 976406 992000 ⟨2000,0⟩ 979485 ⟨72,0⟩ 5795 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

#print axioms costs2_27

end
end N18.Coupled
