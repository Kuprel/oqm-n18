import N18.Coupled.Test
import N18.HingeChord

/-! # Convex interpolation on the polygon of possible cut masses -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

theorem price_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a v b g a' v' b' g' : ℝ) (x : E) :
    price p u (s*a+t*a') (s*v+t*v') (s*b+t*b') (s*g+t*g') x ≤
      s*price p u a v b g x + t*price p u a' v' b' g' x := by
  simp only [price,mul_add]
  rw [add_add_add_comm]
  have hf : lower p u (s*a+t*a') (s*v+t*v') x = s*lower p u a v x + t*lower p u a' v' x := by
    unfold lower
    linear_combination -remainder p u x * he
  have hg : upper p u (s*a+t*a') (s*b+t*b') (s*g+t*g') x =
      s*upper p u a b g x + t*upper p u a' b' g' x := by
    unfold upper
    linear_combination -topFee p u x * he
  rw [hf,hg]
  exact add_le_add (max_interp hs ht _ _) (max_interp hs ht _ _)

theorem average_chord {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s+t=1)
    (p : ℝ) (u : Direction) (a v b g a' v' b' g' : ℝ) :
    average p u (s*a+t*a') (s*v+t*v') (s*b+t*b') (s*g+t*g') ≤
      s*average p u a v b g+t*average p u a' v' b' g' := by
  have hi := integral_mono (price_int p u (s*a+t*a') (s*v+t*v') (s*b+t*b') (s*g+t*g'))
    (((price_int p u a v b g).const_mul s).add ((price_int p u a' v' b' g').const_mul t))
    (price_chord hs ht he p u a v b g a' v' b' g')
  erw [integral_add ((price_int p u a v b g).const_mul s) ((price_int p u a' v' b' g').const_mul t),
    integral_const_mul,integral_const_mul] at hi
  unfold average
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hi (mul_nonneg (by norm_num) (total_pos pole).le)

def lo (a : ℝ) := max (-(1/4)*a) (a-1)
def hi (a : ℝ) := min a (1/4*(1-a))
def Pass (p a v b g m : ℝ) : Prop :=
  ∀ u, average p u a v b g + m^2 ≤ (1-a)*(1-b)+v*g

variable {p a v b g m : ℝ}

theorem vertical {l r : ℝ} (hl : Pass p a l b g m) (hr : Pass p a r b g m)
    (hx : l ≤ v) (hy : v ≤ r) : Pass p a v b g m := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · rw [show v = l from le_antisymm (hy.trans h.ge) hx]
    exact hl
  let t := (v-l)/(r-l)
  have hpos := sub_pos.mpr h
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hpos.le
  have ht' : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hy _)
  have hs := sub_nonneg.mpr ht'
  have he : (1-t)*l+t*r=v := by unfold t; field_simp; ring
  intro u
  have bound := average_chord hs ht (by ring) p u a l b g a r b g
  rw [he,show (1-t)*a+t*a=a by ring,show (1-t)*b+t*b=b by ring,
      show (1-t)*g+t*g=g by ring] at bound
  linarith only [bound,mul_le_mul_of_nonneg_left (hl u) hs,
    mul_le_mul_of_nonneg_left (hr u) ht,congrArg (· * g) he]

theorem along {a' v' b' g' m' t : ℝ}
    (h : Pass p a v b g m) (h' : Pass p a' v' b' g' m')
    (hh : (a'-a)*(b'-b)+(v'-v)*(g'-g) ≤ (m+m')^2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Pass p ((1-t)*a+t*a') ((1-t)*v+t*v') ((1-t)*b+t*b') ((1-t)*g+t*g') 0 := by
  intro u
  have hs := sub_nonneg.mpr ht'
  have hb := average_chord hs ht (by ring) p u a v b g a' v' b' g'
  linarith only [hb,mul_le_mul_of_nonneg_left (h u) hs,mul_le_mul_of_nonneg_left (h' u) ht,
    mul_le_mul_of_nonneg_left hh (mul_nonneg ht hs),sq_nonneg ((1-t)*m-t*m')]

structure Knot where
  a : ℝ
  b : ℝ
  g : ℝ
  m : ℝ

def Knot.Valid (k : Knot) (p : ℝ) : Prop :=
  Pass p k.a (lo k.a) k.b k.g k.m ∧ Pass p k.a (hi k.a) k.b k.g k.m

def Knot.Reaches (k l : Knot) : Prop :=
  k.a < l.a ∧ (l.a ≤ 1/5 ∨ 1/5 ≤ k.a) ∧ (l.a ≤ 4/5 ∨ 4/5 ≤ k.a) ∧
  (l.a-k.a)*(l.b-k.b)+(lo l.a-lo k.a)*(l.g-k.g) ≤ (k.m+l.m)^2 ∧
  (l.a-k.a)*(l.b-k.b)+(hi l.a-hi k.a)*(l.g-k.g) ≤ (k.m+l.m)^2

theorem Knot.segment {k l : Knot} (hk : k.Valid p) (hl : l.Valid p)
    (step : k.Reaches l) (ha : k.a ≤ a) (ha' : a ≤ l.a)
    (hv : Range (1/4) a v) (u : Direction) :
    ∃ b g, average p u a v b g ≤ (1-a)*(1-b)+v*g := by
  obtain ⟨h,hu,hd,hlow,hup⟩ := step
  have hh := sub_pos.mpr h
  let t := (a-k.a)/(l.a-k.a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hh.le
  have ht' : t ≤ 1 := (div_le_one hh).mpr (sub_le_sub_right ha' _)
  have he : (1-t)*k.a+t*l.a=a := by unfold t; field_simp; ring
  have h₁ : (1-t)*lo k.a+t*lo l.a=lo a := by
    unfold lo
    rcases hd with h|h
    · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith only [he]
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
      linarith only [he]
  have h₂ : (1-t)*hi k.a+t*hi l.a=hi a := by
    unfold hi
    rcases hu with h|h
    · rw [min_eq_left (by linarith),min_eq_left (by linarith),min_eq_left (by linarith)]
      linarith only [he]
    · rw [min_eq_right (by linarith),min_eq_right (by linarith),min_eq_right (by linarith)]
      linarith only [he]
  have fst := along hk.1 hl.1 hlow ht ht'
  have snd := along hk.2 hl.2 hup ht ht'
  rw [he,h₁] at fst
  rw [he,h₂] at snd
  refine ⟨(1-t)*k.b+t*l.b,(1-t)*k.g+t*l.g,?_⟩
  simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
    vertical fst snd hv.2.2.1 hv.2.2.2 u

#print axioms Knot.segment
end
end N18.Coupled
