import N18.Coupled.Penalty
import N18.DoubleBound

/-! # Corrected hinge costs at one longitude -/
namespace N18.Coupled
open Radial MeasureTheory Quadrature
noncomputable section

structure Bill where
  c : ℝ
  a : ℝ
  v : ℝ
  b : ℝ
  g : ℝ

namespace Bill
def Bounded (q : Bill) : Prop := |q.a| ≤ 1 ∧ |q.v| ≤ 1 ∧ |q.b| ≤ 1 ∧ |q.g| ≤ 1

def south (q : Bill) (L Z : ℝ) := q.a*S q.c L Z+q.v*H L Z+q.c*Z
def north (q : Bill) (L Z : ℝ) := q.a*N q.c L Z+q.b*Q L Z+q.g*F L Z-q.c*Z

def fee (q : Bill) (L Z T : ℝ) :=
  let M := max |T| (q.c*Z)
  max (M - q.south L Z) 0 + max (M - q.north L Z) 0 + penalty L Z

def both (q : Bill) (L Z X Y : ℝ) := q.fee L Z (X+Y) + q.fee L Z (X-Y)

theorem north_control {q : Bill} (hq : q.Bounded) : Controls q.north penN := by
  obtain ⟨ha,hv,hb,hg⟩ := hq
  simpa only [zero_mul,zero_add,add_zero] using!
    ((((N_control q.c).shrink ha).add (Q_control.shrink hb)).add
      (F_control.shrink hg)).sub (Controls.line 0 q.c)

theorem south_control {q : Bill} (hq : q.Bounded) : Controls q.south penS := by
  obtain ⟨ha,hv,hb,hg⟩ := hq
  simpa only [zero_mul,zero_add,add_zero] using!
    (((S_control q.c).shrink ha).add (H_control.shrink hv)).add (Controls.line 0 q.c)

theorem fee_even (q : Bill) (L Z T : ℝ) : q.fee L Z (-T) = q.fee L Z T := by simp [fee]
theorem both_even_left (q : Bill) (L Z X Y : ℝ) : q.both L Z (-X) Y = q.both L Z X Y := by
  unfold both
  rw [show -X+Y=-(X-Y) by ring,show -X-Y=-(X+Y) by ring,fee_even,fee_even,add_comm]
theorem both_even_right (q : Bill) (L Z X Y : ℝ) : q.both L Z X (-Y) = q.both L Z X Y := by
  unfold both
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem ramp_mul {r : ℝ} (hr : 0 ≤ r) (t L Z : ℝ) :
    kink t (r*L) (r*Z) = r*kink t L Z := by
  unfold kink
  rw [mul_max_of_nonneg _ _ hr,mul_zero,mul_sub,mul_left_comm t r]

theorem fee_mul {r : ℝ} (hr : 0 ≤ r) (q : Bill) (L Z T : ℝ) :
    q.fee (r*L) (r*Z) (r*T) = r*q.fee L Z T := by
  have hn : q.north (r*L) (r*Z) = r*q.north L Z := by
    simp only [north,N,Q,F,ramp_mul hr]
    ring
  have hs : q.south (r*L) (r*Z) = r*q.south L Z := by
    simp only [south,S,H,ramp_mul hr]
    ring
  have hp : penalty (r*L) (r*Z) = r*penalty L Z := by
    simp only [penalty,penS,penN,PN,PF,PH,ramp_mul hr]
    ring
  unfold fee
  rw [hn,hs,hp,abs_mul,abs_of_nonneg hr,mul_left_comm q.c r,← mul_max_of_nonneg _ _ hr]
  simp only [mul_add,mul_max_of_nonneg _ _ hr,mul_zero,mul_sub]

theorem both_mul {r : ℝ} (hr : 0 ≤ r) (q : Bill) (L Z X Y : ℝ) :
    q.both (r*L) (r*Z) (r*X) (r*Y) = r*q.both L Z X Y := by
  rw [both,both,← mul_add,← mul_sub,fee_mul hr,fee_mul hr,mul_add]

end Bill

def adjusted (p : ℝ) (u : Direction) (a v b g : ℝ) (x : E) :=
  price p u a v b g x + lift penalty x

theorem adjusted_int (p : ℝ) (u : Direction) (a v b g : ℝ) :
    Integrable (adjusted p u a v b g) :=
  (price_int p u a v b g).add meanPenalty.int

theorem adjusted_total (p : ℝ) (u : Direction) (a v b g : ℝ) :
    (∫ x, adjusted p u a v b g x) = 2*total pole*(average p u a v b g+40.92378) := by
  unfold adjusted average
  rw [integral_add (price_int _ _ _ _ _ _) meanPenalty.int,meanPenalty.totalEq]
  field_simp [(total_pos pole).ne']

theorem fee_at (p : ℝ) (u : Direction) (a v b g : ℝ) (x : E) :
    adjusted p u a v b g x = (Bill.mk (bias p) a v b g).fee
      (lengthMass x) |charge pole x| (amp p u x) := by
  have he (x y : ℝ) : max (x-y) 0 = max x y - y := by
    simp only [max_def]
    split_ifs <;> linarith
  unfold adjusted price lower upper topFee remainder lift Bill.fee Bill.north Bill.south
  simp only [he |amp p u x| (bias p * |charge pole x|)]
  congr 3 <;> ring

#print axioms fee_at
end
end N18.Coupled

