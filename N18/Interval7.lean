import N18.CertificateData

/-!
# Exact inequalities on 300000/1000000 ≤ 2p - 1 ≤ 310000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 150000000

theorem interval7 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 300000/1000000 ≤ bias p) (hu : bias p ≤ 310000/1000000) : OneBit p := by
  have lo : read D strip7.lo ≤ bias p := by
    norm_num [read, D, strip7]
    linarith
  have hi : bias p ≤ read D strip7.hi := by
    norm_num [read, D, strip7]
    linarith
  have h0 : (Knot.mk 0 (read D 165130) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 300000/1000000)]
  have h1 : (knot D 19000 165130 2000).Valid p := by
    apply validate strip7 angles128 arc101 adaptive7 hp hq lo hi (by decide) (by decide)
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
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      refine rows 1 (by decide +kernel) ?_
      decide +kernel
  have h2 : (knot D 32000 201000 19740).Valid p := by
    apply validate strip7 angles64 arc56 fine28 hp hq lo hi (by decide) (by decide)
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
  have h3 : (knot D 110000 275000 57770).Valid p := by
    apply validate strip7 angles16 arc24 arc20 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 12 (by decide +kernel) ?_
      decide +kernel
  have h4 : (knot D 250000 360000 51740).Valid p := by
    apply validate strip7 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 360000 490000 71350).Valid p := by
    apply validate strip7 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 490000 645000 74760).Valid p := by
    apply validate strip7 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 620000 765000 56630).Valid p := by
    apply validate strip7 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h8 : (knot D 730000 835000 36800).Valid p := by
    apply validate strip7 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h9 : (knot D 800000 890000 25790).Valid p := by
    apply validate strip7 angles8 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h10 : (knot D 850000 915000 11770).Valid p := by
    apply validate strip7 angles8 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 165130) hp hq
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

#print axioms interval7
end
end N18.Quadrature.Exact.Certificate
