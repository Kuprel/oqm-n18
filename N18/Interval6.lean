import N18.CertificateData

/-!
# Exact inequalities on 310000/1000000 ≤ 2p - 1 ≤ 320000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 150000000

theorem interval6 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 310000/1000000 ≤ bias p) (hu : bias p ≤ 320000/1000000) : OneBit p := by
  have lo : read D strip6.lo ≤ bias p := by
    norm_num [read, D, strip6]
    linarith
  have hi : bias p ≤ read D strip6.hi := by
    norm_num [read, D, strip6]
    linarith
  have h0 : (Knot.mk 0 (read D 175340) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 310000/1000000)]
  have h1 : (knot D 26500 175340 1500).Valid p := by
    apply validate strip6 angles64 arc60 adaptive6 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      decide +kernel
  have h2 : (knot D 52000 230000 35930).Valid p := by
    apply validate strip6 angles32 arc48 fine24 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      decide +kernel
  have h3 : (knot D 160000 300000 51860).Valid p := by
    apply validate strip6 angles16 arc18 fine14 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 280000 410000 64010).Valid p := by
    apply validate strip6 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 390000 540000 59730).Valid p := by
    apply validate strip6 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 510000 670000 66590).Valid p := by
    apply validate strip6 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 630000 770000 46510).Valid p := by
    apply validate strip6 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h8 : (knot D 730000 840000 39060).Valid p := by
    apply validate strip6 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h9 : (knot D 780000 890000 11410).Valid p := by
    apply validate strip6 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h10 : (knot D 845000 890000 3500).Valid p := by
    apply validate strip6 angles8 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 175340) hp hq
  refine Knot.back h0 h1 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h1 h2 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h2 h3 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h3 h4 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h4 h5 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h5 h6 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h6 h7 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h7 h8 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h8 h9 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h9 h10 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  apply Knot.last hp hq (by linarith)
  norm_num [knot, read, D]
  linarith

#print axioms interval6
end
end N18.Quadrature.Exact.Certificate
