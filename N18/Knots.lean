import N18.HingeChord
import N18.Budget

namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p b : ℝ}

theorem first_valid (hp : 1/2 < p) (hq : p < 1) (h : 0 ≤ b)
    (hb : b*(1+bias p^2) ≤ 2*bias p^2) : (Knot.mk 0 b 0).Valid p := by
  intro u
  have hc := bias_pos hp
  have hc' : bias p < 1 := by unfold bias; linarith
  have ht : b*(bias p + 1/bias p) ≤ 2*bias p := by
    apply le_of_mul_le_mul_right _ hc
    field_simp
    linarith only [hb]
  have he (x : E) : bill p u 0 b x = 2*remainder p u x + 2*bias p*|charge pole x|
      - b*slopeLaw (bias p) x := by
    have hk : b*slopeLaw (bias p) x ≤ 2*bias p*|charge pole x| := by
      refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have hr : 0 ≤ remainder p u x := le_max_right _ _
    rw [bill_eq,below,above,zero_mul,zero_mul,sub_zero,sub_zero,topFee,
        max_eq_left hr,max_eq_left (by linarith only [hr,hk])]
    ring
  change balance p u 0 b + 0^2 ≤ (1-0)*(1-b)
  have ha := (remainder_int p u).const_mul (2:ℝ)
  have he' := (int_charge pole).abs.const_mul (2*bias p)
  unfold balance
  simp_rw [he]
  erw [integral_sub (ha.add he') ((slope_int _).const_mul b),
    integral_add ha he',integral_const_mul,integral_const_mul,integral_const_mul,
    remainder_total hp hq,slope_sum hc hc']
  change (2*((1-bias p)*total pole) + 2*bias p*total pole - b*(2*total pole)) /
    (2*total pole) + 0^2 ≤ (1-0)*(1-b)
  have hz := total_pos pole
  field_simp
  linarith

def Knot.Enough (k : Knot) (p : ℝ) :=
  ∀ u : Direction, ∀ a : ℝ, k.a ≤ a → a ≤ 1 → ∃ b, balance p u a b ≤ (1-a)*(1-b)

theorem Knot.back {k l : Knot} (hk : k.Valid p) (hl : l.Valid p)
    (h : k.Reaches l) (h' : l.Enough p) : k.Enough p := by
  intro u a ha ha'
  rcases le_total l.a a with h1|h1
  · exact h' u a h1 ha'
  · exact segment hk hl h ha h1 u

theorem Knot.last {k : Knot} (hp : 1/2 < p) (hq : p < 1)
    (h : bias p ≤ 1/2) (h' : 1-k.a ≤ bias p/2) : k.Enough p := by
  intro u a h0 h1
  exact balance_tail u hp hq h h1 (by linarith)

theorem first_enough (hp : 1/2 < p) (hq : p < 1)
    (h : (Knot.mk 0 b 0).Enough p) : OneBit p :=
  of_balance hp hq h

#print axioms first_valid
end
end N18.Radial
