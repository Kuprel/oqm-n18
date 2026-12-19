import N18.CertificateData

/-!
# Exact inequalities on 320000/1000000 ≤ 2p - 1 ≤ 333333/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 150000000

theorem interval5 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 320000/1000000 ≤ bias p) (hu : bias p ≤ 333333/1000000) : OneBit p := by
  have lo : read D strip5.lo ≤ bias p := by
    norm_num [read, D, strip5]
    linarith
  have hi : bias p ≤ read D strip5.hi := by
    norm_num [read, D, strip5]
    linarith
  have h0 : (Knot.mk 0 (read D 185770) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 320000/1000000)]
  have h1 : (knot D 31000 185770 1500).Valid p := by
    apply validate strip5 angles64 arc43 adaptive5 hp hq lo hi (by decide) (by decide)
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
      decide +kernel
  have h2 : (knot D 65000 240000 41790).Valid p := by
    apply validate strip5 angles32 arc38 fine20 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      decide +kernel
  have h3 : (knot D 190000 320000 60130).Valid p := by
    apply validate strip5 angles8 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 320000 460000 76920).Valid p := by
    apply validate strip5 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 470000 630000 83630).Valid p := by
    apply validate strip5 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 610000 760000 53220).Valid p := by
    apply validate strip5 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 730000 830000 40540).Valid p := by
    apply validate strip5 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h8 : (knot D 780000 890000 17830).Valid p := by
    apply validate strip5 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h9 : (knot D 840000 900000 10600).Valid p := by
    apply validate strip5 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 185770) hp hq
  refine Knot.back h0 h1 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h1 h2 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h2 h3 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h3 h4 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h4 h5 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h5 h6 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h6 h7 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h7 h8 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h8 h9 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  apply Knot.last hp hq (by linarith)
  norm_num [knot, read, D]
  linarith

#print axioms interval5
end
end N18.Quadrature.Exact.Certificate
