import N18.Coupled.Data
import N18.Coupled.Rows

/-! # Exact inequalities on 216000/1000000 ≤ 2p − 1 ≤ 226000/1000000 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 500000000

theorem costs3_2 :
    rule256.test latitude132 direction3_2
        216000 976406 10000 ⟨0,2500⟩ 134087 ⟨0,25273⟩ 5668 = true ∧
    rule256.test latitude132 direction3_2
        216000 976406 10000 ⟨10000,0⟩ 134087 ⟨0,25273⟩ 5668 = true ∧
    rule256.test latitude132 direction3_2
        226000 974144 10000 ⟨0,2500⟩ 139660 ⟨0,26033⟩ 5668 = true ∧
    rule256.test latitude132 direction3_2
        226000 974144 10000 ⟨10000,0⟩ 139660 ⟨0,26033⟩ 5668 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    refine rows 12 (by decide +kernel) ?_
    decide +kernel

theorem costs3_3 :
    rule256.test latitude63 direction3_3
        216000 976406 22000 ⟨0,5500⟩ 149078 ⟨0,20655⟩ 9735 = true ∧
    rule256.test latitude63 direction3_3
        216000 976406 22000 ⟨22000,0⟩ 149078 ⟨0,20655⟩ 9735 = true ∧
    rule256.test latitude63 direction3_3
        226000 974144 22000 ⟨0,5500⟩ 153690 ⟨0,21908⟩ 9735 = true ∧
    rule256.test latitude63 direction3_3
        226000 974144 22000 ⟨22000,0⟩ 153690 ⟨0,21908⟩ 9735 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    refine rows 24 (by decide +kernel) ?_
    refine rows 24 (by decide +kernel) ?_
    decide +kernel

theorem costs3_4 :
    rule128.test latitude38 direction3_4
        216000 976406 50000 ⟨0,12500⟩ 166377 ⟨0,12750⟩ 17203 = true ∧
    rule128.test latitude38 direction3_4
        216000 976406 50000 ⟨50000,0⟩ 166377 ⟨0,12750⟩ 17203 = true ∧
    rule128.test latitude38 direction3_4
        226000 974144 50000 ⟨0,12500⟩ 171191 ⟨0,14663⟩ 17203 = true ∧
    rule128.test latitude38 direction3_4
        226000 974144 50000 ⟨50000,0⟩ 171191 ⟨0,14663⟩ 17203 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_5 :
    rule128.test latitude36 direction3_5
        216000 976406 82000 ⟨0,20500⟩ 193392 ⟨10346,0⟩ 23172 = true ∧
    rule128.test latitude36 direction3_5
        216000 976406 82000 ⟨82000,0⟩ 193392 ⟨10346,0⟩ 23172 = true ∧
    rule128.test latitude36 direction3_5
        226000 974144 82000 ⟨0,20500⟩ 197418 ⟨8216,0⟩ 23172 = true ∧
    rule128.test latitude36 direction3_5
        226000 974144 82000 ⟨82000,0⟩ 197418 ⟨8216,0⟩ 23172 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_6 :
    rule128.test latitude24 direction3_6
        216000 976406 125000 ⟨0,31250⟩ 227875 ⟨26632,0⟩ 27483 = true ∧
    rule128.test latitude24 direction3_6
        216000 976406 125000 ⟨125000,0⟩ 227875 ⟨26632,0⟩ 27483 = true ∧
    rule128.test latitude24 direction3_6
        226000 974144 125000 ⟨0,31250⟩ 232681 ⟨27031,0⟩ 27483 = true ∧
    rule128.test latitude24 direction3_6
        226000 974144 125000 ⟨125000,0⟩ 232681 ⟨27031,0⟩ 27483 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_7 :
    rule128.test latitude27 direction3_7
        216000 976406 165000 ⟨0,41250⟩ 282127 ⟨36624,0⟩ 23301 = true ∧
    rule128.test latitude27 direction3_7
        216000 976406 165000 ⟨165000,0⟩ 282127 ⟨36624,0⟩ 23301 = true ∧
    rule128.test latitude27 direction3_7
        226000 974144 165000 ⟨0,41250⟩ 286875 ⟨37012,0⟩ 23301 = true ∧
    rule128.test latitude27 direction3_7
        226000 974144 165000 ⟨165000,0⟩ 286875 ⟨37012,0⟩ 23301 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_8 :
    rule128.test latitude25 direction3_8
        216000 976406 200000 ⟨0,50000⟩ 320816 ⟨44733,0⟩ 18445 = true ∧
    rule128.test latitude25 direction3_8
        216000 976406 200000 ⟨200000,0⟩ 320816 ⟨44733,0⟩ 18445 = true ∧
    rule128.test latitude25 direction3_8
        226000 974144 200000 ⟨0,50000⟩ 323292 ⟨45443,0⟩ 18445 = true ∧
    rule128.test latitude25 direction3_8
        226000 974144 200000 ⟨200000,0⟩ 323292 ⟨45443,0⟩ 18445 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_9 :
    rule128.test latitude28 direction3_9
        216000 976406 235000 ⟨0,58750⟩ 369522 ⟨46310,0⟩ 23883 = true ∧
    rule128.test latitude28 direction3_9
        216000 976406 235000 ⟨191250,0⟩ 369522 ⟨46310,0⟩ 23883 = true ∧
    rule128.test latitude28 direction3_9
        226000 974144 235000 ⟨0,58750⟩ 373100 ⟨47783,0⟩ 23883 = true ∧
    rule128.test latitude28 direction3_9
        226000 974144 235000 ⟨191250,0⟩ 373100 ⟨47783,0⟩ 23883 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_10 :
    rule128.test latitude32 direction3_10
        216000 976406 275000 ⟨0,68750⟩ 418236 ⟨48066,0⟩ 20987 = true ∧
    rule128.test latitude32 direction3_10
        216000 976406 275000 ⟨181250,0⟩ 418236 ⟨48066,0⟩ 20987 = true ∧
    rule128.test latitude32 direction3_10
        226000 974144 275000 ⟨0,68750⟩ 422819 ⟨49709,0⟩ 20987 = true ∧
    rule128.test latitude32 direction3_10
        226000 974144 275000 ⟨181250,0⟩ 422819 ⟨49709,0⟩ 20987 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_11 :
    rule128.test latitude34 direction3_11
        216000 976406 315000 ⟨0,78750⟩ 456615 ⟨49509,0⟩ 18339 = true ∧
    rule128.test latitude34 direction3_11
        216000 976406 315000 ⟨171250,0⟩ 456615 ⟨49509,0⟩ 18339 = true ∧
    rule128.test latitude34 direction3_11
        226000 974144 315000 ⟨0,78750⟩ 461484 ⟨51380,0⟩ 18339 = true ∧
    rule128.test latitude34 direction3_11
        226000 974144 315000 ⟨171250,0⟩ 461484 ⟨51380,0⟩ 18339 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_12 :
    rule128.test latitude33 direction3_12
        216000 976406 350000 ⟨0,87500⟩ 486637 ⟨40554,0⟩ 16715 = true ∧
    rule128.test latitude33 direction3_12
        216000 976406 350000 ⟨162500,0⟩ 486637 ⟨40554,0⟩ 16715 = true ∧
    rule128.test latitude33 direction3_12
        226000 974144 350000 ⟨0,87500⟩ 495212 ⟨48725,0⟩ 16715 = true ∧
    rule128.test latitude33 direction3_12
        226000 974144 350000 ⟨162500,0⟩ 495212 ⟨48725,0⟩ 16715 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_13 :
    rule128.test latitude30 direction3_13
        216000 976406 385000 ⟨0,96250⟩ 519196 ⟨7609,0⟩ 22793 = true ∧
    rule128.test latitude30 direction3_13
        216000 976406 385000 ⟨153750,0⟩ 519196 ⟨7609,0⟩ 22793 = true ∧
    rule128.test latitude30 direction3_13
        226000 974144 385000 ⟨0,96250⟩ 530362 ⟨11798,0⟩ 22793 = true ∧
    rule128.test latitude30 direction3_13
        226000 974144 385000 ⟨153750,0⟩ 530362 ⟨11798,0⟩ 22793 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_14 :
    rule128.test latitude32 direction3_14
        216000 976406 430000 ⟨0,107500⟩ 557645 ⟨0,18522⟩ 22233 = true ∧
    rule128.test latitude32 direction3_14
        216000 976406 430000 ⟨142500,0⟩ 557645 ⟨0,18522⟩ 22233 = true ∧
    rule128.test latitude32 direction3_14
        226000 974144 430000 ⟨0,107500⟩ 563847 ⟨0,4276⟩ 22233 = true ∧
    rule128.test latitude32 direction3_14
        226000 974144 430000 ⟨142500,0⟩ 563847 ⟨0,4276⟩ 22233 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_15 :
    rule128.test latitude30 direction3_15
        216000 976406 480000 ⟨0,120000⟩ 594271 ⟨0,33780⟩ 23662 = true ∧
    rule128.test latitude30 direction3_15
        216000 976406 480000 ⟨130000,0⟩ 594271 ⟨0,33780⟩ 23662 = true ∧
    rule128.test latitude30 direction3_15
        226000 974144 480000 ⟨0,120000⟩ 600986 ⟨0,22990⟩ 23662 = true ∧
    rule128.test latitude30 direction3_15
        226000 974144 480000 ⟨130000,0⟩ 600986 ⟨0,22990⟩ 23662 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_16 :
    rule128.test latitude22 direction3_16
        216000 976406 535000 ⟨0,133750⟩ 630552 ⟨0,41917⟩ 25569 = true ∧
    rule128.test latitude22 direction3_16
        216000 976406 535000 ⟨116250,0⟩ 630552 ⟨0,41917⟩ 25569 = true ∧
    rule128.test latitude22 direction3_16
        226000 974144 535000 ⟨0,133750⟩ 640291 ⟨0,38597⟩ 25569 = true ∧
    rule128.test latitude22 direction3_16
        226000 974144 535000 ⟨116250,0⟩ 640291 ⟨0,38597⟩ 25569 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_17 :
    rule128.test latitude18 direction3_17
        216000 976406 605000 ⟨0,151250⟩ 673047 ⟨0,46467⟩ 31859 = true ∧
    rule128.test latitude18 direction3_17
        216000 976406 605000 ⟨98750,0⟩ 673047 ⟨0,46467⟩ 31859 = true ∧
    rule128.test latitude18 direction3_17
        226000 974144 605000 ⟨0,151250⟩ 684321 ⟨0,46660⟩ 31859 = true ∧
    rule128.test latitude18 direction3_17
        226000 974144 605000 ⟨98750,0⟩ 684321 ⟨0,46660⟩ 31859 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_18 :
    rule128.test latitude15 direction3_18
        216000 976406 695000 ⟨0,173750⟩ 722148 ⟨0,44933⟩ 36695 = true ∧
    rule128.test latitude15 direction3_18
        216000 976406 695000 ⟨76250,0⟩ 722148 ⟨0,44933⟩ 36695 = true ∧
    rule128.test latitude15 direction3_18
        226000 974144 695000 ⟨0,173750⟩ 732698 ⟨0,44854⟩ 36695 = true ∧
    rule128.test latitude15 direction3_18
        226000 974144 695000 ⟨76250,0⟩ 732698 ⟨0,44854⟩ 36695 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_19 :
    rule128.test latitude14 direction3_19
        216000 976406 800000 ⟨0,200000⟩ 775369 ⟨0,34763⟩ 37107 = true ∧
    rule128.test latitude14 direction3_19
        216000 976406 800000 ⟨50000,0⟩ 775369 ⟨0,34763⟩ 37107 = true ∧
    rule128.test latitude14 direction3_19
        226000 974144 800000 ⟨0,200000⟩ 784902 ⟨0,34419⟩ 37107 = true ∧
    rule128.test latitude14 direction3_19
        226000 974144 800000 ⟨50000,0⟩ 784902 ⟨0,34419⟩ 37107 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_20 :
    rule128.test latitude14 direction3_20
        216000 976406 870000 ⟨0,130000⟩ 827776 ⟨0,23658⟩ 30251 = true ∧
    rule128.test latitude14 direction3_20
        216000 976406 870000 ⟨32500,0⟩ 827776 ⟨0,23658⟩ 30251 = true ∧
    rule128.test latitude14 direction3_20
        226000 974144 870000 ⟨0,130000⟩ 826856 ⟨0,23283⟩ 30251 = true ∧
    rule128.test latitude14 direction3_20
        226000 974144 870000 ⟨32500,0⟩ 826856 ⟨0,23283⟩ 30251 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_21 :
    rule128.test latitude17 direction3_21
        216000 976406 920000 ⟨0,80000⟩ 881905 ⟨0,15345⟩ 25628 = true ∧
    rule128.test latitude17 direction3_21
        216000 976406 920000 ⟨20000,0⟩ 881905 ⟨0,15345⟩ 25628 = true ∧
    rule128.test latitude17 direction3_21
        226000 974144 920000 ⟨0,80000⟩ 880112 ⟨0,15126⟩ 25628 = true ∧
    rule128.test latitude17 direction3_21
        226000 974144 920000 ⟨20000,0⟩ 880112 ⟨0,15126⟩ 25628 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_22 :
    rule128.test latitude14 direction3_22
        216000 976406 956000 ⟨0,44000⟩ 924253 ⟨0,10560⟩ 17212 = true ∧
    rule128.test latitude14 direction3_22
        216000 976406 956000 ⟨11000,0⟩ 924253 ⟨0,10560⟩ 17212 = true ∧
    rule128.test latitude14 direction3_22
        226000 974144 956000 ⟨0,44000⟩ 924637 ⟨0,9792⟩ 17212 = true ∧
    rule128.test latitude14 direction3_22
        226000 974144 956000 ⟨11000,0⟩ 924637 ⟨0,9792⟩ 17212 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_23 :
    rule128.test latitude14 direction3_23
        216000 976406 978000 ⟨0,22000⟩ 955273 ⟨0,1563⟩ 13063 = true ∧
    rule128.test latitude14 direction3_23
        216000 976406 978000 ⟨5500,0⟩ 955273 ⟨0,1563⟩ 13063 = true ∧
    rule128.test latitude14 direction3_23
        226000 974144 978000 ⟨0,22000⟩ 956195 ⟨0,1285⟩ 13063 = true ∧
    rule128.test latitude14 direction3_23
        226000 974144 978000 ⟨5500,0⟩ 956195 ⟨0,1285⟩ 13063 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

theorem costs3_24 :
    rule128.test latitude19 direction3_24
        216000 976406 992000 ⟨0,8000⟩ 979485 ⟨72,0⟩ 6016 = true ∧
    rule128.test latitude19 direction3_24
        216000 976406 992000 ⟨2000,0⟩ 979485 ⟨72,0⟩ 6016 = true ∧
    rule128.test latitude19 direction3_24
        226000 974144 992000 ⟨0,8000⟩ 977074 ⟨2,0⟩ 6016 = true ∧
    rule128.test latitude19 direction3_24
        226000 974144 992000 ⟨2000,0⟩ 977074 ⟨2,0⟩ 6016 = true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold Rule.test
    decide +kernel

#print axioms costs3_24

end
end N18.Coupled
