import N18.Coupled.Bounds5
import N18.Coupled.Initial5
import N18.Coupled.Checks5

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem coupled5 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h₀ : 237000/1000000 ≤ bias p) (h₁ : bias p ≤ 250000/1000000) :
    OneBit p := by
  have hl : read D slab5.c₀ ≤ bias p := by
    simpa only [slab5,Exact.read,D,Nat.cast_ofNat] using h₀
  have hr : bias p ≤ read D slab5.c₁ := by
    simpa only [slab5,Exact.read,D,Nat.cast_ofNat] using h₁
  obtain ⟨l,r,h⟩ := slab5.represent hp hq hl hr
  have u0 := begin_chain h
  have u1 := add_line h u0
    (check_line h rule256 latitude150 direction5_1 line5_1 ⟨0,1500⟩ ⟨6000,0⟩ ends5_1 costs5_1) joins5_1
  have u2 := add_line h u1
    (check_line h rule256 latitude111 direction5_2 line5_2 ⟨0,2750⟩ ⟨11000,0⟩ ends5_2 costs5_2) joins5_2
  have u3 := add_line h u2
    (check_line h rule256 latitude55 direction5_3 line5_3 ⟨0,6000⟩ ⟨24000,0⟩ ends5_3 costs5_3) joins5_3
  have u4 := add_line h u3
    (check_line h rule128 latitude38 direction5_4 line5_4 ⟨0,15000⟩ ⟨60000,0⟩ ends5_4 costs5_4) joins5_4
  have u5 := add_line h u4
    (check_line h rule128 latitude30 direction5_5 line5_5 ⟨0,24000⟩ ⟨96000,0⟩ ends5_5 costs5_5) joins5_5
  have u6 := add_line h u5
    (check_line h rule128 latitude27 direction5_6 line5_6 ⟨0,37500⟩ ⟨150000,0⟩ ends5_6 costs5_6) joins5_6
  have u7 := add_line h u6
    (check_line h rule128 latitude25 direction5_7 line5_7 ⟨0,50000⟩ ⟨200000,0⟩ ends5_7 costs5_7) joins5_7
  have u8 := add_line h u7
    (check_line h rule128 latitude27 direction5_8 line5_8 ⟨0,61250⟩ ⟨188750,0⟩ ends5_8 costs5_8) joins5_8
  have u9 := add_line h u8
    (check_line h rule128 latitude30 direction5_9 line5_9 ⟨0,72500⟩ ⟨177500,0⟩ ends5_9 costs5_9) joins5_9
  have u10 := add_line h u9
    (check_line h rule128 latitude29 direction5_10 line5_10 ⟨0,83750⟩ ⟨166250,0⟩ ends5_10 costs5_10) joins5_10
  have u11 := add_line h u10
    (check_line h rule128 latitude23 direction5_11 line5_11 ⟨0,93750⟩ ⟨156250,0⟩ ends5_11 costs5_11) joins5_11
  have u12 := add_line h u11
    (check_line h rule128 latitude31 direction5_12 line5_12 ⟨0,105000⟩ ⟨145000,0⟩ ends5_12 costs5_12) joins5_12
  have u13 := add_line h u12
    (check_line h rule128 latitude29 direction5_13 line5_13 ⟨0,117500⟩ ⟨132500,0⟩ ends5_13 costs5_13) joins5_13
  have u14 := add_line h u13
    (check_line h rule128 latitude25 direction5_14 line5_14 ⟨0,132500⟩ ⟨117500,0⟩ ends5_14 costs5_14) joins5_14
  have u15 := add_line h u14
    (check_line h rule128 latitude17 direction5_15 line5_15 ⟨0,150000⟩ ⟨100000,0⟩ ends5_15 costs5_15) joins5_15
  have u16 := add_line h u15
    (check_line h rule128 latitude13 direction5_16 line5_16 ⟨0,172500⟩ ⟨77500,0⟩ ends5_16 costs5_16) joins5_16
  have u17 := add_line h u16
    (check_line h rule128 latitude11 direction5_17 line5_17 ⟨0,200000⟩ ⟨50000,0⟩ ends5_17 costs5_17) joins5_17
  have u18 := add_line h u17
    (check_line h rule128 latitude11 direction5_18 line5_18 ⟨0,115000⟩ ⟨28750,0⟩ ends5_18 costs5_18) joins5_18
  have u19 := add_line h u18
    (check_line h rule128 latitude11 direction5_19 line5_19 ⟨0,60000⟩ ⟨15000,0⟩ ends5_19 costs5_19) joins5_19
  have u20 := add_line h u19
    (check_line h rule128 latitude11 direction5_20 line5_20 ⟨0,26000⟩ ⟨6500,0⟩ ends5_20 costs5_20) joins5_20
  have u21 := add_line h u20
    (check_line h rule128 latitude16 direction5_21 line5_21 ⟨0,8000⟩ ⟨2000,0⟩ ends5_21 costs5_21) joins5_21
  exact finish_chain h (by linarith) (by linarith) u21
    (by norm_num [Line.strand,line5_21,Exact.read,D])

#print axioms coupled5
end N18.Coupled
