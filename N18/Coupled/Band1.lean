import N18.Coupled.Bounds1
import N18.Coupled.Initial1
import N18.Coupled.Checks1

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem coupled1 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h₀ : 200000/1000000 ≤ bias p) (h₁ : bias p ≤ 207500/1000000) :
    OneBit p := by
  have hl : read D slab1.c₀ ≤ bias p := by
    simpa only [slab1,Exact.read,D,Nat.cast_ofNat] using h₀
  have hr : bias p ≤ read D slab1.c₁ := by
    simpa only [slab1,Exact.read,D,Nat.cast_ofNat] using h₁
  obtain ⟨l,r,h⟩ := slab1.represent hp hq hl hr
  have u0 := begin_chain h
  have u1 := add_line h u0
    (check_line h rule256 latitude215 direction1_1 line1_1 ⟨0,1500⟩ ⟨6000,0⟩ ends1_1 costs1_1) joins1_1
  have u2 := add_line h u1
    (check_line h rule256 latitude156 direction1_2 line1_2 ⟨0,2250⟩ ⟨9000,0⟩ ends1_2 costs1_2) joins1_2
  have u3 := add_line h u2
    (check_line h rule256 latitude87 direction1_3 line1_3 ⟨0,5000⟩ ⟨20000,0⟩ ends1_3 costs1_3) joins1_3
  have u4 := add_line h u3
    (check_line h rule128 latitude43 direction1_4 line1_4 ⟨0,11500⟩ ⟨46000,0⟩ ends1_4 costs1_4) joins1_4
  have u5 := add_line h u4
    (check_line h rule128 latitude35 direction1_5 line1_5 ⟨0,18000⟩ ⟨72000,0⟩ ends1_5 costs1_5) joins1_5
  have u6 := add_line h u5
    (check_line h rule128 latitude27 direction1_6 line1_6 ⟨0,26250⟩ ⟨105000,0⟩ ends1_6 costs1_6) joins1_6
  have u7 := add_line h u6
    (check_line h rule128 latitude16 direction1_7 line1_7 ⟨0,35000⟩ ⟨140000,0⟩ ends1_7 costs1_7) joins1_7
  have u8 := add_line h u7
    (check_line h rule128 latitude30 direction1_8 line1_8 ⟨0,42500⟩ ⟨170000,0⟩ ends1_8 costs1_8) joins1_8
  have u9 := add_line h u8
    (check_line h rule128 latitude43 direction1_9 line1_9 ⟨0,50000⟩ ⟨200000,0⟩ ends1_9 costs1_9) joins1_9
  have u10 := add_line h u9
    (check_line h rule128 latitude32 direction1_10 line1_10 ⟨0,58750⟩ ⟨191250,0⟩ ends1_10 costs1_10) joins1_10
  have u11 := add_line h u10
    (check_line h rule128 latitude43 direction1_11 line1_11 ⟨0,67500⟩ ⟨182500,0⟩ ends1_11 costs1_11) joins1_11
  have u12 := add_line h u11
    (check_line h rule128 latitude41 direction1_12 line1_12 ⟨0,76250⟩ ⟨173750,0⟩ ends1_12 costs1_12) joins1_12
  have u13 := add_line h u12
    (check_line h rule128 latitude44 direction1_13 line1_13 ⟨0,83750⟩ ⟨166250,0⟩ ends1_13 costs1_13) joins1_13
  have u14 := add_line h u13
    (check_line h rule128 latitude35 direction1_14 line1_14 ⟨0,91250⟩ ⟨158750,0⟩ ends1_14 costs1_14) joins1_14
  have u15 := add_line h u14
    (check_line h rule128 latitude38 direction1_15 line1_15 ⟨0,98750⟩ ⟨151250,0⟩ ends1_15 costs1_15) joins1_15
  have u16 := add_line h u15
    (check_line h rule128 latitude38 direction1_16 line1_16 ⟨0,107500⟩ ⟨142500,0⟩ ends1_16 costs1_16) joins1_16
  have u17 := add_line h u16
    (check_line h rule128 latitude29 direction1_17 line1_17 ⟨0,116250⟩ ⟨133750,0⟩ ends1_17 costs1_17) joins1_17
  have u18 := add_line h u17
    (check_line h rule128 latitude32 direction1_18 line1_18 ⟨0,127500⟩ ⟨122500,0⟩ ends1_18 costs1_18) joins1_18
  have u19 := add_line h u18
    (check_line h rule128 latitude23 direction1_19 line1_19 ⟨0,141250⟩ ⟨108750,0⟩ ends1_19 costs1_19) joins1_19
  have u20 := add_line h u19
    (check_line h rule128 latitude19 direction1_20 line1_20 ⟨0,157500⟩ ⟨92500,0⟩ ends1_20 costs1_20) joins1_20
  have u21 := add_line h u20
    (check_line h rule128 latitude17 direction1_21 line1_21 ⟨0,178750⟩ ⟨71250,0⟩ ends1_21 costs1_21) joins1_21
  have u22 := add_line h u21
    (check_line h rule128 latitude19 direction1_22 line1_22 ⟨0,200000⟩ ⟨50000,0⟩ ends1_22 costs1_22) joins1_22
  have u23 := add_line h u22
    (check_line h rule128 latitude18 direction1_23 line1_23 ⟨0,155000⟩ ⟨38750,0⟩ ends1_23 costs1_23) joins1_23
  have u24 := add_line h u23
    (check_line h rule128 latitude21 direction1_24 line1_24 ⟨0,120000⟩ ⟨30000,0⟩ ends1_24 costs1_24) joins1_24
  have u25 := add_line h u24
    (check_line h rule128 latitude19 direction1_25 line1_25 ⟨0,90000⟩ ⟨22500,0⟩ ends1_25 costs1_25) joins1_25
  have u26 := add_line h u25
    (check_line h rule128 latitude23 direction1_26 line1_26 ⟨0,65000⟩ ⟨16250,0⟩ ends1_26 costs1_26) joins1_26
  have u27 := add_line h u26
    (check_line h rule128 latitude22 direction1_27 line1_27 ⟨0,44000⟩ ⟨11000,0⟩ ends1_27 costs1_27) joins1_27
  have u28 := add_line h u27
    (check_line h rule128 latitude27 direction1_28 line1_28 ⟨0,28000⟩ ⟨7000,0⟩ ends1_28 costs1_28) joins1_28
  have u29 := add_line h u28
    (check_line h rule128 latitude18 direction1_29 line1_29 ⟨0,16000⟩ ⟨4000,0⟩ ends1_29 costs1_29) joins1_29
  have u30 := add_line h u29
    (check_line h rule128 latitude27 direction1_30 line1_30 ⟨0,8000⟩ ⟨2000,0⟩ ends1_30 costs1_30) joins1_30
  exact finish_chain h (by linarith) (by linarith) u30
    (by norm_num [Line.strand,line1_30,Exact.read,D])

#print axioms coupled1
end N18.Coupled
