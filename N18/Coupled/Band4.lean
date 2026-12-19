import N18.Coupled.Bounds4
import N18.Coupled.Initial4
import N18.Coupled.Checks4

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem coupled4 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h₀ : 226000/1000000 ≤ bias p) (h₁ : bias p ≤ 237000/1000000) :
    OneBit p := by
  have hl : read D slab4.c₀ ≤ bias p := by
    simpa only [slab4,Exact.read,D,Nat.cast_ofNat] using h₀
  have hr : bias p ≤ read D slab4.c₁ := by
    simpa only [slab4,Exact.read,D,Nat.cast_ofNat] using h₁
  obtain ⟨l,r,h⟩ := slab4.represent hp hq hl hr
  have u0 := begin_chain h
  have u1 := add_line h u0
    (check_line h rule256 latitude164 direction4_1 line4_1 ⟨0,1500⟩ ⟨6000,0⟩ ends4_1 costs4_1) joins4_1
  have u2 := add_line h u1
    (check_line h rule256 latitude125 direction4_2 line4_2 ⟨0,2500⟩ ⟨10000,0⟩ ends4_2 costs4_2) joins4_2
  have u3 := add_line h u2
    (check_line h rule256 latitude61 direction4_3 line4_3 ⟨0,5500⟩ ⟨22000,0⟩ ends4_3 costs4_3) joins4_3
  have u4 := add_line h u3
    (check_line h rule128 latitude37 direction4_4 line4_4 ⟨0,12500⟩ ⟨50000,0⟩ ends4_4 costs4_4) joins4_4
  have u5 := add_line h u4
    (check_line h rule128 latitude30 direction4_5 line4_5 ⟨0,20000⟩ ⟨80000,0⟩ ends4_5 costs4_5) joins4_5
  have u6 := add_line h u5
    (check_line h rule128 latitude24 direction4_6 line4_6 ⟨0,28750⟩ ⟨115000,0⟩ ends4_6 costs4_6) joins4_6
  have u7 := add_line h u6
    (check_line h rule128 latitude24 direction4_7 line4_7 ⟨0,38750⟩ ⟨155000,0⟩ ends4_7 costs4_7) joins4_7
  have u8 := add_line h u7
    (check_line h rule128 latitude39 direction4_8 line4_8 ⟨0,50000⟩ ⟨200000,0⟩ ends4_8 costs4_8) joins4_8
  have u9 := add_line h u8
    (check_line h rule128 latitude33 direction4_9 line4_9 ⟨0,61250⟩ ⟨188750,0⟩ ends4_9 costs4_9) joins4_9
  have u10 := add_line h u9
    (check_line h rule128 latitude32 direction4_10 line4_10 ⟨0,72500⟩ ⟨177500,0⟩ ends4_10 costs4_10) joins4_10
  have u11 := add_line h u10
    (check_line h rule128 latitude31 direction4_11 line4_11 ⟨0,82500⟩ ⟨167500,0⟩ ends4_11 costs4_11) joins4_11
  have u12 := add_line h u11
    (check_line h rule128 latitude28 direction4_12 line4_12 ⟨0,92500⟩ ⟨157500,0⟩ ends4_12 costs4_12) joins4_12
  have u13 := add_line h u12
    (check_line h rule128 latitude31 direction4_13 line4_13 ⟨0,103750⟩ ⟨146250,0⟩ ends4_13 costs4_13) joins4_13
  have u14 := add_line h u13
    (check_line h rule128 latitude30 direction4_14 line4_14 ⟨0,116250⟩ ⟨133750,0⟩ ends4_14 costs4_14) joins4_14
  have u15 := add_line h u14
    (check_line h rule128 latitude26 direction4_15 line4_15 ⟨0,130000⟩ ⟨120000,0⟩ ends4_15 costs4_15) joins4_15
  have u16 := add_line h u15
    (check_line h rule128 latitude18 direction4_16 line4_16 ⟨0,146250⟩ ⟨103750,0⟩ ends4_16 costs4_16) joins4_16
  have u17 := add_line h u16
    (check_line h rule128 latitude17 direction4_17 line4_17 ⟨0,170000⟩ ⟨80000,0⟩ ends4_17 costs4_17) joins4_17
  have u18 := add_line h u17
    (check_line h rule128 latitude13 direction4_18 line4_18 ⟨0,200000⟩ ⟨50000,0⟩ ends4_18 costs4_18) joins4_18
  have u19 := add_line h u18
    (check_line h rule128 latitude16 direction4_19 line4_19 ⟨0,115000⟩ ⟨28750,0⟩ ends4_19 costs4_19) joins4_19
  have u20 := add_line h u19
    (check_line h rule128 latitude13 direction4_20 line4_20 ⟨0,60000⟩ ⟨15000,0⟩ ends4_20 costs4_20) joins4_20
  have u21 := add_line h u20
    (check_line h rule128 latitude15 direction4_21 line4_21 ⟨0,26000⟩ ⟨6500,0⟩ ends4_21 costs4_21) joins4_21
  have u22 := add_line h u21
    (check_line h rule128 latitude17 direction4_22 line4_22 ⟨0,8000⟩ ⟨2000,0⟩ ends4_22 costs4_22) joins4_22
  exact finish_chain h (by linarith) (by linarith) u22
    (by norm_num [Line.strand,line4_22,Exact.read,D])

#print axioms coupled4
end N18.Coupled
