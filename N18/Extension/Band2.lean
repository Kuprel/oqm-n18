import N18.Extension.Checks2
import N18.Extension.Ends

/-!
# Simulation on 265000/1000000 ≤ 2p - 1 ≤ 280000/1000000
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem extend2 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 265000/1000000 ≤ bias p) (hu : bias p ≤ 280000/1000000) : OneBit p := by
  have hb : bias p ≤ 3/10 := by linarith
  have lo : read D band2.lo ≤ bias p := by
    norm_num [Exact.read,D,band2]
    linarith
  have hi : bias p ≤ read D band2.hi := by
    norm_num [Exact.read,D,band2]
    linarith
  have h0 : (Anchor.mk 0 (read D 154596) 0).Valid p := by
    apply start_at hp hq hb hl
    all_goals norm_num [slope,denom,δ,Exact.read,D]
  have h1 : (anchor 22000 154596 1500).Valid p :=
    Extension.validate band2 angles64 latitude102 custom2 hp hq lo hi (by decide) (by decide)
      knot2_1.1 knot2_1.2
  have h2 : (anchor 27000 188000 11480).Valid p :=
    Extension.validate band2 angles32 latitude52 direction28 hp hq lo hi (by decide) (by decide)
      knot2_2.1 knot2_2.2
  have h3 : (anchor 100000 240000 60600).Valid p :=
    Extension.validate band2 angles32 latitude32 direction22 hp hq lo hi (by decide) (by decide)
      knot2_3.1 knot2_3.2
  have h4 : (anchor 240000 370000 74490).Valid p :=
    Extension.validate band2 angles8 latitude16 direction14 hp hq lo hi (by decide) (by decide)
      knot2_4.1 knot2_4.2
  have h5 : (anchor 400000 505000 73880).Valid p :=
    Extension.validate band2 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot2_5.1 knot2_5.2
  have h6 : (anchor 560000 610000 62900).Valid p :=
    Extension.validate band2 angles8 latitude8 direction8 hp hq lo hi (by decide) (by decide)
      knot2_6.1 knot2_6.2
  have h7 : (anchor 700000 700000 51610).Valid p :=
    Extension.validate band2 angles8 latitude8 direction8 hp hq lo hi (by decide) (by decide)
      knot2_7.1 knot2_7.2
  have h8 : (anchor 760000 765000 48130).Valid p :=
    Extension.validate band2 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot2_8.1 knot2_8.2
  have h9 : (anchor 840000 840000 29510).Valid p :=
    Extension.validate band2 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot2_9.1 knot2_9.2
  have h10 : (anchor 890000 890000 20930).Valid p :=
    Extension.validate band2 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot2_10.1 knot2_10.2
  have h11 : (anchor 920000 925000 14510).Valid p :=
    Extension.validate band2 angles8 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot2_11.1 knot2_11.2
  have h12 : (anchor 940000 940000 4060).Valid p :=
    Extension.validate band2 angles8 latitude12 latitude10 hp hq lo hi (by decide) (by decide)
      knot2_12.1 knot2_12.2
  apply of_first (b := read D 154596) hp hq hb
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

#print axioms extend2
end
end N18.Extension
