import N18.Coupled.Bounds3
import N18.Coupled.Initial3
import N18.Coupled.Checks3

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem coupled3 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h₀ : 216000/1000000 ≤ bias p) (h₁ : bias p ≤ 226000/1000000) :
    OneBit p := by
  have hl : read D slab3.c₀ ≤ bias p := by
    simpa only [slab3,Exact.read,D,Nat.cast_ofNat] using h₀
  have hr : bias p ≤ read D slab3.c₁ := by
    simpa only [slab3,Exact.read,D,Nat.cast_ofNat] using h₁
  obtain ⟨l,r,h⟩ := slab3.represent hp hq hl hr
  have u0 := begin_chain h
  have u1 := add_line h u0
    (check_line h rule256 latitude179 direction3_1 line3_1 ⟨0,1500⟩ ⟨6000,0⟩ ends3_1 costs3_1) joins3_1
  have u2 := add_line h u1
    (check_line h rule256 latitude132 direction3_2 line3_2 ⟨0,2500⟩ ⟨10000,0⟩ ends3_2 costs3_2) joins3_2
  have u3 := add_line h u2
    (check_line h rule256 latitude63 direction3_3 line3_3 ⟨0,5500⟩ ⟨22000,0⟩ ends3_3 costs3_3) joins3_3
  have u4 := add_line h u3
    (check_line h rule128 latitude38 direction3_4 line3_4 ⟨0,12500⟩ ⟨50000,0⟩ ends3_4 costs3_4) joins3_4
  have u5 := add_line h u4
    (check_line h rule128 latitude36 direction3_5 line3_5 ⟨0,20500⟩ ⟨82000,0⟩ ends3_5 costs3_5) joins3_5
  have u6 := add_line h u5
    (check_line h rule128 latitude24 direction3_6 line3_6 ⟨0,31250⟩ ⟨125000,0⟩ ends3_6 costs3_6) joins3_6
  have u7 := add_line h u6
    (check_line h rule128 latitude27 direction3_7 line3_7 ⟨0,41250⟩ ⟨165000,0⟩ ends3_7 costs3_7) joins3_7
  have u8 := add_line h u7
    (check_line h rule128 latitude25 direction3_8 line3_8 ⟨0,50000⟩ ⟨200000,0⟩ ends3_8 costs3_8) joins3_8
  have u9 := add_line h u8
    (check_line h rule128 latitude28 direction3_9 line3_9 ⟨0,58750⟩ ⟨191250,0⟩ ends3_9 costs3_9) joins3_9
  have u10 := add_line h u9
    (check_line h rule128 latitude32 direction3_10 line3_10 ⟨0,68750⟩ ⟨181250,0⟩ ends3_10 costs3_10) joins3_10
  have u11 := add_line h u10
    (check_line h rule128 latitude34 direction3_11 line3_11 ⟨0,78750⟩ ⟨171250,0⟩ ends3_11 costs3_11) joins3_11
  have u12 := add_line h u11
    (check_line h rule128 latitude33 direction3_12 line3_12 ⟨0,87500⟩ ⟨162500,0⟩ ends3_12 costs3_12) joins3_12
  have u13 := add_line h u12
    (check_line h rule128 latitude30 direction3_13 line3_13 ⟨0,96250⟩ ⟨153750,0⟩ ends3_13 costs3_13) joins3_13
  have u14 := add_line h u13
    (check_line h rule128 latitude32 direction3_14 line3_14 ⟨0,107500⟩ ⟨142500,0⟩ ends3_14 costs3_14) joins3_14
  have u15 := add_line h u14
    (check_line h rule128 latitude30 direction3_15 line3_15 ⟨0,120000⟩ ⟨130000,0⟩ ends3_15 costs3_15) joins3_15
  have u16 := add_line h u15
    (check_line h rule128 latitude22 direction3_16 line3_16 ⟨0,133750⟩ ⟨116250,0⟩ ends3_16 costs3_16) joins3_16
  have u17 := add_line h u16
    (check_line h rule128 latitude18 direction3_17 line3_17 ⟨0,151250⟩ ⟨98750,0⟩ ends3_17 costs3_17) joins3_17
  have u18 := add_line h u17
    (check_line h rule128 latitude15 direction3_18 line3_18 ⟨0,173750⟩ ⟨76250,0⟩ ends3_18 costs3_18) joins3_18
  have u19 := add_line h u18
    (check_line h rule128 latitude14 direction3_19 line3_19 ⟨0,200000⟩ ⟨50000,0⟩ ends3_19 costs3_19) joins3_19
  have u20 := add_line h u19
    (check_line h rule128 latitude14 direction3_20 line3_20 ⟨0,130000⟩ ⟨32500,0⟩ ends3_20 costs3_20) joins3_20
  have u21 := add_line h u20
    (check_line h rule128 latitude17 direction3_21 line3_21 ⟨0,80000⟩ ⟨20000,0⟩ ends3_21 costs3_21) joins3_21
  have u22 := add_line h u21
    (check_line h rule128 latitude14 direction3_22 line3_22 ⟨0,44000⟩ ⟨11000,0⟩ ends3_22 costs3_22) joins3_22
  have u23 := add_line h u22
    (check_line h rule128 latitude14 direction3_23 line3_23 ⟨0,22000⟩ ⟨5500,0⟩ ends3_23 costs3_23) joins3_23
  have u24 := add_line h u23
    (check_line h rule128 latitude19 direction3_24 line3_24 ⟨0,8000⟩ ⟨2000,0⟩ ends3_24 costs3_24) joins3_24
  exact finish_chain h (by linarith) (by linarith) u24
    (by norm_num [Line.strand,line3_24,Exact.read,D])

#print axioms coupled3
end N18.Coupled
