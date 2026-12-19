import N18.Coupled.Bounds2
import N18.Coupled.Initial2
import N18.Coupled.Checks2

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem coupled2 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h₀ : 207500/1000000 ≤ bias p) (h₁ : bias p ≤ 216000/1000000) :
    OneBit p := by
  have hl : read D slab2.c₀ ≤ bias p := by
    simpa only [slab2,Exact.read,D,Nat.cast_ofNat] using h₀
  have hr : bias p ≤ read D slab2.c₁ := by
    simpa only [slab2,Exact.read,D,Nat.cast_ofNat] using h₁
  obtain ⟨l,r,h⟩ := slab2.represent hp hq hl hr
  have u0 := begin_chain h
  have u1 := add_line h u0
    (check_line h rule256 latitude196 direction2_1 line2_1 ⟨0,1500⟩ ⟨6000,0⟩ ends2_1 costs2_1) joins2_1
  have u2 := add_line h u1
    (check_line h rule256 latitude138 direction2_2 line2_2 ⟨0,2500⟩ ⟨10000,0⟩ ends2_2 costs2_2) joins2_2
  have u3 := add_line h u2
    (check_line h rule256 latitude68 direction2_3 line2_3 ⟨0,5250⟩ ⟨21000,0⟩ ends2_3 costs2_3) joins2_3
  have u4 := add_line h u3
    (check_line h rule128 latitude42 direction2_4 line2_4 ⟨0,11500⟩ ⟨46000,0⟩ ends2_4 costs2_4) joins2_4
  have u5 := add_line h u4
    (check_line h rule128 latitude34 direction2_5 line2_5 ⟨0,18000⟩ ⟨72000,0⟩ ends2_5 costs2_5) joins2_5
  have u6 := add_line h u5
    (check_line h rule128 latitude27 direction2_6 line2_6 ⟨0,26250⟩ ⟨105000,0⟩ ends2_6 costs2_6) joins2_6
  have u7 := add_line h u6
    (check_line h rule128 latitude16 direction2_7 line2_7 ⟨0,35000⟩ ⟨140000,0⟩ ends2_7 costs2_7) joins2_7
  have u8 := add_line h u7
    (check_line h rule128 latitude24 direction2_8 line2_8 ⟨0,42500⟩ ⟨170000,0⟩ ends2_8 costs2_8) joins2_8
  have u9 := add_line h u8
    (check_line h rule128 latitude27 direction2_9 line2_9 ⟨0,50000⟩ ⟨200000,0⟩ ends2_9 costs2_9) joins2_9
  have u10 := add_line h u9
    (check_line h rule128 latitude29 direction2_10 line2_10 ⟨0,57500⟩ ⟨192500,0⟩ ends2_10 costs2_10) joins2_10
  have u11 := add_line h u10
    (check_line h rule128 latitude34 direction2_11 line2_11 ⟨0,66250⟩ ⟨183750,0⟩ ends2_11 costs2_11) joins2_11
  have u12 := add_line h u11
    (check_line h rule128 latitude37 direction2_12 line2_12 ⟨0,75000⟩ ⟨175000,0⟩ ends2_12 costs2_12) joins2_12
  have u13 := add_line h u12
    (check_line h rule128 latitude38 direction2_13 line2_13 ⟨0,83750⟩ ⟨166250,0⟩ ends2_13 costs2_13) joins2_13
  have u14 := add_line h u13
    (check_line h rule128 latitude34 direction2_14 line2_14 ⟨0,93750⟩ ⟨156250,0⟩ ends2_14 costs2_14) joins2_14
  have u15 := add_line h u14
    (check_line h rule128 latitude33 direction2_15 line2_15 ⟨0,102500⟩ ⟨147500,0⟩ ends2_15 costs2_15) joins2_15
  have u16 := add_line h u15
    (check_line h rule128 latitude33 direction2_16 line2_16 ⟨0,112500⟩ ⟨137500,0⟩ ends2_16 costs2_16) joins2_16
  have u17 := add_line h u16
    (check_line h rule128 latitude30 direction2_17 line2_17 ⟨0,123750⟩ ⟨126250,0⟩ ends2_17 costs2_17) joins2_17
  have u18 := add_line h u17
    (check_line h rule128 latitude22 direction2_18 line2_18 ⟨0,137500⟩ ⟨112500,0⟩ ends2_18 costs2_18) joins2_18
  have u19 := add_line h u18
    (check_line h rule128 latitude18 direction2_19 line2_19 ⟨0,155000⟩ ⟨95000,0⟩ ends2_19 costs2_19) joins2_19
  have u20 := add_line h u19
    (check_line h rule128 latitude16 direction2_20 line2_20 ⟨0,177500⟩ ⟨72500,0⟩ ends2_20 costs2_20) joins2_20
  have u21 := add_line h u20
    (check_line h rule128 latitude16 direction2_21 line2_21 ⟨0,200000⟩ ⟨50000,0⟩ ends2_21 costs2_21) joins2_21
  have u22 := add_line h u21
    (check_line h rule128 latitude15 direction2_22 line2_22 ⟨0,145000⟩ ⟨36250,0⟩ ends2_22 costs2_22) joins2_22
  have u23 := add_line h u22
    (check_line h rule128 latitude18 direction2_23 line2_23 ⟨0,100000⟩ ⟨25000,0⟩ ends2_23 costs2_23) joins2_23
  have u24 := add_line h u23
    (check_line h rule128 latitude18 direction2_24 line2_24 ⟨0,65000⟩ ⟨16250,0⟩ ends2_24 costs2_24) joins2_24
  have u25 := add_line h u24
    (check_line h rule128 latitude18 direction2_25 line2_25 ⟨0,38000⟩ ⟨9500,0⟩ ends2_25 costs2_25) joins2_25
  have u26 := add_line h u25
    (check_line h rule128 latitude17 direction2_26 line2_26 ⟨0,20000⟩ ⟨5000,0⟩ ends2_26 costs2_26) joins2_26
  have u27 := add_line h u26
    (check_line h rule128 latitude21 direction2_27 line2_27 ⟨0,8000⟩ ⟨2000,0⟩ ends2_27 costs2_27) joins2_27
  exact finish_chain h (by linarith) (by linarith) u27
    (by norm_num [Line.strand,line2_27,Exact.read,D])

#print axioms coupled2
end N18.Coupled
