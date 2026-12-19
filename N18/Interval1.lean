import N18.CertificateData

/-!
# Exact inequalities on 410000/1000000 ≤ 2p - 1 ≤ 500000/1000000

Every knot below has a squared margin. The two tests at that knot cover
the bias interval. The inequalities in `Knot.back` cover every intervening
cut probability. The analytic bound `Knot.last` treats the remaining tail.
-/
namespace N18.Quadrature.Exact.Certificate
open Radial
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 25000000

theorem interval1 {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : 410000/1000000 ≤ bias p) (hu : bias p ≤ 500000/1000000) : OneBit p := by
  have lo : read D strip1.lo ≤ bias p := by
    norm_num [read, D, strip1]
    linarith
  have hi : bias p ≤ read D strip1.hi := by
    norm_num [read, D, strip1]
    linarith
  have h0 : (Knot.mk 0 (read D 287810) 0).Valid p := by
    apply first_valid hp hq (read_nneg _ _)
    norm_num [read, D]
    nlinarith only [hl, sq_nonneg (bias p - 410000/1000000)]
  have h1 : (knot D 130000 320000 65130).Valid p := by
    apply validate strip1 angles16 arc14 fine12 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h2 : (knot D 270000 450000 70570).Valid p := by
    apply validate strip1 angles8 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h3 : (knot D 420000 640000 100150).Valid p := by
    apply validate strip1 angles8 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h4 : (knot D 610000 780000 63290).Valid p := by
    apply validate strip1 angles4 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h5 : (knot D 690000 860000 19150).Valid p := by
    apply validate strip1 angles4 arc8 arc6 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  have h6 : (knot D 795000 870000 18780).Valid p := by
    apply validate strip1 angles8 arc10 arc8 hp hq lo hi (by decide) (by decide)
    · decide +kernel
    · decide +kernel
  apply first_enough (b := read D 287810) hp hq
  refine Knot.back h0 h1 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h1 h2 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h2 h3 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h3 h4 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h4 h5 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  refine Knot.back h5 h6 (by norm_num [Knot.Reaches, knot, read, D]) ?_
  apply Knot.last hp hq (by linarith)
  norm_num [knot, read, D]
  linarith

#print axioms interval1
end
end N18.Quadrature.Exact.Certificate
