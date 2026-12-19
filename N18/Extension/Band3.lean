import N18.Extension.Checks3
import N18.Extension.Ends

/-!
# Simulation on 255000/1000000 ≤ 2p - 1 ≤ 265000/1000000
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem extend3 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 255000/1000000 ≤ bias p) (hu : bias p ≤ 265000/1000000) : OneBit p := by
  have hb : bias p ≤ 3/10 := by linarith
  have lo : read D band3.lo ≤ bias p := by
    norm_num [Exact.read,D,band3]
    linarith
  have hi : bias p ≤ read D band3.hi := by
    norm_num [Exact.read,D,band3]
    linarith
  have h0 : (Anchor.mk 0 (read D 144603) 0).Valid p := by
    apply start_at hp hq hb hl
    all_goals norm_num [slope,denom,δ,Exact.read,D]
  have h1 : (anchor 14000 144603 1500).Valid p :=
    Extension.validate band3 angles128 latitude116 custom3 hp hq lo hi (by decide) (by decide)
      knot3_1.1 knot3_1.2
  have h2 : (anchor 20000 174000 12890).Valid p :=
    Extension.validate band3 angles64 latitude76 direction38 hp hq lo hi (by decide) (by decide)
      knot3_2.1 knot3_2.2
  have h3 : (anchor 100000 233000 57070).Valid p :=
    Extension.validate band3 angles32 latitude32 direction22 hp hq lo hi (by decide) (by decide)
      knot3_3.1 knot3_3.2
  have h4 : (anchor 220000 355000 64750).Valid p :=
    Extension.validate band3 angles8 latitude16 direction14 hp hq lo hi (by decide) (by decide)
      knot3_4.1 knot3_4.2
  have h5 : (anchor 390000 480000 81110).Valid p :=
    Extension.validate band3 angles8 latitude12 direction10 hp hq lo hi (by decide) (by decide)
      knot3_5.1 knot3_5.2
  have h6 : (anchor 570000 600000 67460).Valid p :=
    Extension.validate band3 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot3_6.1 knot3_6.2
  have h7 : (anchor 700000 700000 48330).Valid p :=
    Extension.validate band3 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot3_7.1 knot3_7.2
  have h8 : (anchor 780000 780000 33950).Valid p :=
    Extension.validate band3 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot3_8.1 knot3_8.2
  have h9 : (anchor 850000 850000 37390).Valid p :=
    Extension.validate band3 angles16 latitude14 latitude12 hp hq lo hi (by decide) (by decide)
      knot3_9.1 knot3_9.2
  have h10 : (anchor 900000 900000 13350).Valid p :=
    Extension.validate band3 angles8 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot3_10.1 knot3_10.2
  have h11 : (anchor 930000 930000 19890).Valid p :=
    Extension.validate band3 angles16 latitude14 latitude12 hp hq lo hi (by decide) (by decide)
      knot3_11.1 knot3_11.2
  have h12 : (anchor 958000 958000 8160).Valid p :=
    Extension.validate band3 angles8 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot3_12.1 knot3_12.2
  apply of_first (b := read D 144603) hp hq hb
  refine Anchor.back h0 h1 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h1 h2 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h2 h3 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h3 h4 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h4 h5 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h5 h6 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h6 h7 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h7 h8 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h8 h9 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h9 h10 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h10 h11 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h11 h12 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  apply end_at hp hq hb hl
  all_goals norm_num [anchor,Exact.read,D,δ]

#print axioms extend3
end
end N18.Extension
