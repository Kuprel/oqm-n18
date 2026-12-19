import N18.Extension.Checks1
import N18.Extension.Ends

/-!
# Simulation on 280000/1000000 ≤ 2p - 1 ≤ 300000/1000000
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem extend1 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 280000/1000000 ≤ bias p) (hu : bias p ≤ 300000/1000000) : OneBit p := by
  have hb : bias p ≤ 3/10 := by linarith
  have lo : read D band1.lo ≤ bias p := by
    norm_num [Exact.read,D,band1]
    linarith
  have hi : bias p ≤ read D band1.hi := by
    norm_num [Exact.read,D,band1]
    linarith
  have h0 : (Anchor.mk 0 (read D 170041) 0).Valid p := by
    apply start_at hp hq hb hl
    all_goals norm_num [slope,denom,δ,Exact.read,D]
  have h1 : (anchor 36000 170041 2000).Valid p :=
    Extension.validate band1 angles64 latitude52 custom1 hp hq lo hi (by decide) (by decide)
      knot1_1.1 knot1_1.2
  have h2 : (anchor 70000 220000 39460).Valid p :=
    Extension.validate band1 angles32 latitude28 direction18 hp hq lo hi (by decide) (by decide)
      knot1_2.1 knot1_2.2
  have h3 : (anchor 190000 310000 66280).Valid p :=
    Extension.validate band1 angles8 latitude16 direction14 hp hq lo hi (by decide) (by decide)
      knot1_3.1 knot1_3.2
  have h4 : (anchor 330000 445000 71510).Valid p :=
    Extension.validate band1 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot1_4.1 knot1_4.2
  have h5 : (anchor 510000 580000 86660).Valid p :=
    Extension.validate band1 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot1_5.1 knot1_5.2
  have h6 : (anchor 700000 700000 67920).Valid p :=
    Extension.validate band1 angles8 latitude8 direction8 hp hq lo hi (by decide) (by decide)
      knot1_6.1 knot1_6.2
  have h7 : (anchor 730000 730000 68090).Valid p :=
    Extension.validate band1 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot1_7.1 knot1_7.2
  have h8 : (anchor 840000 840000 45130).Valid p :=
    Extension.validate band1 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot1_8.1 knot1_8.2
  have h9 : (anchor 910000 910000 28690).Valid p :=
    Extension.validate band1 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot1_9.1 knot1_9.2
  apply of_first (b := read D 170041) hp hq hb
  refine Anchor.back h0 h1 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h1 h2 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h2 h3 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h3 h4 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h4 h5 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h5 h6 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h6 h7 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h7 h8 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h8 h9 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  apply end_at hp hq hb hl
  all_goals norm_num [anchor,Exact.read,D,δ]

#print axioms extend1
end
end N18.Extension
