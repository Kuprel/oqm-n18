import N18.CertificateData

/-!
# Exact inequalities on 375000/1000000 ≤ 2p - 1 ≤ 410000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

theorem interval2 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 375000/1000000 ≤ bias p) (hu : bias p ≤ 410000/1000000) : OneBit p := by
  have lo : read D strip2.lo ≤ bias p := by
    norm_num [read, D, strip2]
    linarith
  have hi : bias p ≤ read D strip2.hi := by
    norm_num [read, D, strip2]
    linarith
  have h0 : (Knot.mk 0 (read D 246570) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 375000/1000000)]
  have h1 : (knot D 110000 260000 38730).Valid p := by
    apply validate strip2 angles16 arc22 fine14 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 11 (by decide +kernel) ?_
      decide +kernel
  have h2 : (knot D 190000 380000 62660).Valid p := by
    apply validate strip2 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h3 : (knot D 330000 490000 61590).Valid p := by
    apply validate strip2 angles8 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 450000 650000 80630).Valid p := by
    apply validate strip2 angles8 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 600000 750000 43980).Valid p := by
    apply validate strip2 angles4 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 670000 850000 42290).Valid p := by
    apply validate strip2 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 812500 880000 24700).Valid p := by
    apply validate strip2 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 246570) hp hq
  refine Knot.back h0 h1 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h1 h2 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h2 h3 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h3 h4 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h4 h5 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h5 h6 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h6 h7 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  apply Knot.last hp hq (by linarith)
  norm_num [knot, read, D]
  linarith

#print axioms interval2
end
end N18.Quadrature.Exact.Certificate
