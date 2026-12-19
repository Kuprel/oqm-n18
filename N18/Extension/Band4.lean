import N18.Extension.Checks4
import N18.Extension.Ends

/-!
# Simulation on 250000/1000000 ≤ 2p - 1 ≤ 255000/1000000
-/

namespace N18.Extension
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

theorem extend4 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 250000/1000000 ≤ bias p) (hu : bias p ≤ 255000/1000000) : OneBit p := by
  have hb : bias p ≤ 3/10 := by linarith
  have lo : read D band4.lo ≤ bias p := by
    norm_num [Exact.read,D,band4]
    linarith
  have hi : bias p ≤ read D band4.hi := by
    norm_num [Exact.read,D,band4]
    linarith
  have h0 : (Anchor.mk 0 (read D 139702) 0).Valid p := by
    apply start_at hp hq hb hl
    all_goals norm_num [slope,denom,δ,Exact.read,D]
  have h1 : (anchor 11500 139702 1500).Valid p :=
    Extension.validate band4 angles128 latitude135 custom4 hp hq lo hi (by decide) (by decide)
      knot4_1.1 knot4_1.2
  have h2 : (anchor 17000 168000 11000).Valid p :=
    Extension.validate band4 angles64 latitude98 direction46 hp hq lo hi (by decide) (by decide)
      knot4_2.1 knot4_2.2
  have h3 : (anchor 90000 218000 49480).Valid p :=
    Extension.validate band4 angles32 latitude32 direction22 hp hq lo hi (by decide) (by decide)
      knot4_3.1 knot4_3.2
  have h4 : (anchor 210000 310000 55860).Valid p :=
    Extension.validate band4 angles8 latitude16 direction14 hp hq lo hi (by decide) (by decide)
      knot4_4.1 knot4_4.2
  have h5 : (anchor 320000 435000 62670).Valid p :=
    Extension.validate band4 angles8 latitude12 direction10 hp hq lo hi (by decide) (by decide)
      knot4_5.1 knot4_5.2
  have h6 : (anchor 480000 540000 68270).Valid p :=
    Extension.validate band4 angles8 latitude10 direction9 hp hq lo hi (by decide) (by decide)
      knot4_6.1 knot4_6.2
  have h7 : (anchor 610000 635000 48080).Valid p :=
    Extension.validate band4 angles8 latitude8 direction8 hp hq lo hi (by decide) (by decide)
      knot4_7.1 knot4_7.2
  have h8 : (anchor 700000 700000 28420).Valid p :=
    Extension.validate band4 angles8 latitude8 direction8 hp hq lo hi (by decide) (by decide)
      knot4_8.1 knot4_8.2
  have h9 : (anchor 760000 760000 42970).Valid p :=
    Extension.validate band4 angles8 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot4_9.1 knot4_9.2
  have h10 : (anchor 830000 830000 35750).Valid p :=
    Extension.validate band4 angles16 latitude14 latitude12 hp hq lo hi (by decide) (by decide)
      knot4_10.1 knot4_10.2
  have h11 : (anchor 880000 880000 17130).Valid p :=
    Extension.validate band4 angles8 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot4_11.1 knot4_11.2
  have h12 : (anchor 915000 915000 21800).Valid p :=
    Extension.validate band4 angles16 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot4_12.1 knot4_12.2
  have h13 : (anchor 950000 950000 14350).Valid p :=
    Extension.validate band4 angles16 latitude16 latitude14 hp hq lo hi (by decide) (by decide)
      knot4_13.1 knot4_13.2
  have h14 : (anchor 967000 967000 6330).Valid p :=
    Extension.validate band4 angles16 latitude14 latitude12 hp hq lo hi (by decide) (by decide)
      knot4_14.1 knot4_14.2
  apply of_first (b := read D 139702) hp hq hb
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
  refine Anchor.back h12 h13 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  refine Anchor.back h13 h14 (by norm_num [Anchor.Reaches,anchor,Exact.read,D]) ?_
  apply end_at hp hq hb hl
  all_goals norm_num [anchor,Exact.read,D,δ]

#print axioms extend4
end
end N18.Extension
