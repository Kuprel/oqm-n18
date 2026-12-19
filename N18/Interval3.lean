import N18.CertificateData

/-!
# Exact inequalities on 350000/1000000 ≤ 2p - 1 ≤ 375000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

theorem interval3 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 350000/1000000 ≤ bias p) (hu : bias p ≤ 375000/1000000) : OneBit p := by
  have lo : read D strip3.lo ≤ bias p := by
    norm_num [read, D, strip3]
    linarith
  have hi : bias p ≤ read D strip3.hi := by
    norm_num [read, D, strip3]
    linarith
  have h0 : (Knot.mk 0 (read D 218260) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 350000/1000000)]
  have h1 : (knot D 70000 220000 13060).Valid p := by
    apply validate strip3 angles32 arc26 fine16 hp hq lo hi (by decide) (by decide)
    all_goals
      unfold test
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      refine rows 4 (by decide +kernel) ?_
      decide +kernel
  have h2 : (knot D 130000 310000 60450).Valid p := by
    apply validate strip3 angles16 arc14 arc12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h3 : (knot D 270000 450000 81750).Valid p := by
    apply validate strip3 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 440000 620000 88800).Valid p := by
    apply validate strip3 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 590000 770000 64990).Valid p := by
    apply validate strip3 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 710000 860000 43190).Valid p := by
    apply validate strip3 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h7 : (knot D 825000 900000 24940).Valid p := by
    apply validate strip3 angles8 arc12 arc10 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 218260) hp hq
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

#print axioms interval3
end
end N18.Quadrature.Exact.Certificate
