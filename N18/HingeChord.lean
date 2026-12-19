import N18.HingeTest
import N18.SmallTail

/-!
# Evaluating a continuum of subset masses

The loss is convex in both coefficients together. At each vertex of a
piecewise linear curve we keep a squared error allowance. The difference
between the interpolant and the quadratic right side is then controlled
exactly by the sum of two consecutive allowances.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section

theorem max_interp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : ℝ) :
    max (s*x + t*y) 0 ≤ s*max x 0+t*max y 0 :=
  max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
    (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _)))

theorem bill_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a b a' b' : ℝ) (x : E) :
    bill p u (s*a+t*a') (s*b+t*b') x ≤ s*bill p u a b x+t*bill p u a' b' x := by
  simp only [bill_eq,mul_add]
  rw [add_add_add_comm]
  have hf : below p u (s*a+t*a') x = s*below p u a x + t*below p u a' x := by
    unfold below
    linear_combination -remainder p u x * he
  have hg : above p u (s*a+t*a') (s*b+t*b') x = s*above p u a b x + t*above p u a' b' x := by
    unfold above
    linear_combination -topFee p u x * he
  rw [hf,hg]
  exact add_le_add (max_interp hs ht _ _) (max_interp hs ht _ _)

theorem balance_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a b a' b' : ℝ) :
    balance p u (s*a+t*a') (s*b+t*b') ≤ s*balance p u a b+t*balance p u a' b' := by
  have hi := integral_mono (bill_int p u (s*a+t*a') (s*b+t*b'))
    (((bill_int p u a b).const_mul s).add ((bill_int p u a' b').const_mul t))
    (bill_chord hs ht he p u a b a' b')
  erw [integral_add ((bill_int p u a b).const_mul s) ((bill_int p u a' b').const_mul t),
    integral_const_mul,integral_const_mul] at hi
  unfold balance
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (mul_nonneg (by norm_num) (total_pos pole).le)

structure Knot where
  a : ℝ
  b : ℝ
  margin : ℝ

def Knot.Valid (k : Knot) (p : ℝ) : Prop :=
  ∀ u, balance p u k.a k.b + k.margin^2 ≤ (1-k.a)*(1-k.b)

def Knot.Reaches (k l : Knot) : Prop :=
  k.a < l.a ∧ (l.a-k.a)*(l.b-k.b) ≤ (k.margin+l.margin)^2

theorem Knot.segment {k l : Knot} {p a : ℝ} (hk : k.Valid p) (hl : l.Valid p)
    (h : k.Reaches l) (ha : k.a ≤ a) (ha' : a ≤ l.a) (u : Direction) :
    ∃ b, balance p u a b ≤ (1-a)*(1-b) := by
  have hh := sub_pos.mpr h.1
  let t := (a-k.a)/(l.a-k.a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hh.le
  have ht' : t ≤ 1 := (div_le_one hh).mpr (sub_le_sub_right ha' _)
  have hs := sub_nonneg.mpr ht'
  have he : (1-t)*k.a+t*l.a=a := by
    unfold t
    field_simp
    ring
  refine ⟨(1-t)*k.b+t*l.b,?_⟩
  have hp := balance_chord hs ht (by ring) p u k.a k.b l.a l.b
  rw [he] at hp
  apply hp.trans
  conv_rhs => rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (hk u) hs, mul_le_mul_of_nonneg_left (hl u) ht,
    mul_le_mul_of_nonneg_left h.2 (mul_nonneg ht hs),
    sq_nonneg ((1-t)*k.margin-t*l.margin)]

#print axioms Knot.segment
end
end N18.Radial
