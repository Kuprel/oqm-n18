import N18.CertificateData

/-!
# Exact inequalities on 333333/1000000 ≤ 2p - 1 ≤ 350000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

theorem interval4 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 333333/1000000 ≤ bias p) (hu : bias p ≤ 350000/1000000) : OneBit p := by
  have lo : read D strip4.lo ≤ bias p := by
    norm_num [read, D, strip4]
    linarith
  have hi : bias p ≤ read D strip4.hi := by
    norm_num [read, D, strip4]
    linarith
  have h0 : (Knot.mk 0 (read D 199990) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 333333/1000000)]
  have h1 : (knot D 48000 200000 6140).Valid p := by
    apply validate strip4 angles32 arc42 fine20 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      refine rows 3 (by decide +kernel) ?_
      decide +kernel
  have h2 : (knot D 90000 290000 55760).Valid p := by
    apply validate strip4 angles16 arc24 arc20 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 10 (by decide +kernel) ?_
      refine rows 10 (by decide +kernel) ?_
      decide +kernel
  have h3 : (knot D 270000 380000 72020).Valid p := by
    apply validate strip4 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 400000 550000 78810).Valid p := by
    apply validate strip4 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 530000 710000 67460).Valid p := by
    apply validate strip4 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 660000 800000 41500).Valid p := by
    apply validate strip4 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 750000 870000 39590).Valid p := by
    apply validate strip4 angles8 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h8 : (knot D 833400 900000 18250).Valid p := by
    apply validate strip4 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 199990) hp hq
  refine Knot.back h0 h1 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h1 h2 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h2 h3 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h3 h4 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h4 h5 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h5 h6 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h6 h7 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h7 h8 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  apply Knot.last hp hq (by linarith)
  norm_num [knot, read, D]
  linarith

#print axioms interval4
end
end N18.Quadrature.Exact.Certificate
