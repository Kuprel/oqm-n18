import N18.Extension.Tail
import N18.HingeChord
import N18.Budget

/-!
# Connecting the finite certificates to the two analytic ends
-/

namespace N18.Extension
open Radial MeasureTheory
noncomputable section

theorem chargeCost_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a b a' b' : ℝ) (x : E) :
    chargeCost p u (s*a+t*a') (s*b+t*b') x ≤ s*chargeCost p u a b x+t*chargeCost p u a' b' x := by
  simp only [chargeCost,mul_add]
  rw [add_add_add_comm]
  have hf : lowerPart p u (s*a+t*a') x = s*lowerPart p u a x + t*lowerPart p u a' x := by
    unfold lowerPart
    linear_combination -remainder p u x * he
  have hg : upperPart p u (s*a+t*a') (s*b+t*b') x = s*upperPart p u a b x + t*upperPart p u a' b' x := by
    unfold upperPart
    linear_combination -topFee p u x * he
  rw [hf,hg]
  exact add_le_add (max_interp hs ht _ _) (max_interp hs ht _ _)

theorem meanCost_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a b a' b' : ℝ) :
    meanCost p u (s*a+t*a') (s*b+t*b') ≤ s*meanCost p u a b+t*meanCost p u a' b' := by
  have hi := integral_mono (chargeCost_int p u (s*a+t*a') (s*b+t*b'))
    (((chargeCost_int p u a b).const_mul s).add ((chargeCost_int p u a' b').const_mul t))
    (chargeCost_chord hs ht he p u a b a' b')
  erw [integral_add ((chargeCost_int p u a b).const_mul s) ((chargeCost_int p u a' b').const_mul t),
    integral_const_mul,integral_const_mul] at hi
  unfold meanCost
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (mul_nonneg (by norm_num) (total_pos pole).le)

structure Anchor where
  a : ℝ
  b : ℝ
  margin : ℝ

def Anchor.Valid (k : Anchor) (p : ℝ) : Prop :=
  ∀ u, meanCost p u k.a k.b + k.margin^2 ≤ (1-k.a)*(1-k.b)

def Anchor.Reaches (k l : Anchor) : Prop :=
  k.a < l.a ∧ (l.a-k.a)*(l.b-k.b) ≤ (k.margin+l.margin)^2

theorem Anchor.segment {k l : Anchor} {p a : ℝ} (hk : k.Valid p) (hl : l.Valid p)
    (h : k.Reaches l) (ha : k.a ≤ a) (ha' : a ≤ l.a) (u : Direction) :
    ∃ b, meanCost p u a b ≤ (1-a)*(1-b) := by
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
  have hp := meanCost_chord hs ht (by ring) p u k.a k.b l.a l.b
  rw [he] at hp
  apply hp.trans
  conv_rhs => rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (hk u) hs, mul_le_mul_of_nonneg_left (hl u) ht,
    mul_le_mul_of_nonneg_left h.2 (mul_nonneg ht hs),
    sq_nonneg ((1-t)*k.margin-t*l.margin)]


variable {p b : ℝ}

/-- On the second piece of the first draw, the extra slope is smaller
than the slope lost when the minimum takes its second value. -/
theorem primary_le {c : ℝ} (hc : 0 < c) (hu : c ≤ 3/10) (x : E) :
    primary c x ≤ slope c * |charge pole x| := by
  let Z := |charge pole x|
  let L := lengthMass x
  have hz : 0 ≤ Z := abs_nonneg _
  have hl : Z ≤ L := abs_charge_le _ _
  change min (slope c * Z) (base L Z+c*Z) + 11*tip L Z ≤ slope c * Z
  rcases le_total (2*Z) L with h|h
  · rw [tip,max_eq_right (sub_nonpos.mpr h),mul_zero,mul_zero,add_zero]
    exact min_le_left _ _
  · refine (add_le_add (min_le_right _ _) le_rfl).trans ?_
    rw [tip,max_eq_left (sub_nonneg.mpr h),base]
    have hv := mul_le_mul_of_nonneg_right (slope_large hc hu) hz
    unfold δ at *
    linarith

theorem start (hp : 1/2 < p) (hq : p < 1) (hu : bias p ≤ 3/10) (h : 0 ≤ b)
    (ht : b*slope (bias p) ≤ 2*bias p) : (Anchor.mk 0 b 0).Valid p := by
  have hc := bias_pos hp
  intro u
  have he (x : E) : chargeCost p u 0 b x = 2*remainder p u x + 2*bias p*|charge pole x|
      - b*primary (bias p) x := by
    have hk : b*primary (bias p) x ≤ 2*bias p*|charge pole x| := by
      refine le_trans (mul_le_mul_of_nonneg_left (primary_le hc hu x) h) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    have hr : 0 ≤ remainder p u x := le_max_right _ _
    rw [chargeCost,lowerPart,upperPart,zero_mul,zero_mul,sub_zero,sub_zero,topFee,
        max_eq_left hr,max_eq_left (by linarith only [hr,hk])]
    ring
  change meanCost p u 0 b + 0^2 ≤ (1-0)*(1-b)
  have ha := (remainder_int p u).const_mul (2:ℝ)
  have he' := (int_charge pole).abs.const_mul (2*bias p)
  unfold meanCost
  simp_rw [he]
  erw [integral_sub (ha.add he') ((primary_int _).const_mul b),
    integral_add ha he',integral_const_mul,integral_const_mul,integral_const_mul,
    remainder_total hp hq,primary_total hc hu]
  change (2*((1-bias p)*total pole) + 2*bias p*total pole - b*(2*total pole)) /
    (2*total pole) + 0^2 ≤ (1-0)*(1-b)
  have hz := total_pos pole
  field_simp
  linarith

def Anchor.Enough (k : Anchor) (p : ℝ) :=
  ∀ u : Direction, ∀ a : ℝ, k.a ≤ a → a ≤ 1 → ∃ b, meanCost p u a b ≤ (1-a)*(1-b)

theorem Anchor.back {k l : Anchor} (hk : k.Valid p) (hl : l.Valid p)
    (h : k.Reaches l) (h' : l.Enough p) : k.Enough p := by
  intro u a ha ha'
  rcases le_total l.a a with h1|h1
  · exact h' u a h1 ha'
  · exact segment hk hl h ha h1 u


theorem Anchor.last {k : Anchor} (hp : 1/2 < p) (hq : p < 1)
    (hl : 6/25 ≤ bias p) (hu : bias p ≤ 3/10) (ha : 9/10 ≤ k.a)
    (h : (1-k.a)*bias p/2 ≤ bias p^2/2 - 2*k.a*δ) : k.Enough p := by
  intro u a ha' ha₁
  refine ⟨a,tail_bound u hp hq hu (ha.trans ha') ha₁ ?_⟩
  unfold δ at *
  linarith only [h,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ha'),ha']

theorem of_first (hp : 1/2 < p) (hq : p < 1) (hu : bias p ≤ 3/10)
    (h : (Anchor.mk 0 b 0).Enough p) : OneBit p :=
  of_meanCost hp hq hu h

end
end N18.Extension
