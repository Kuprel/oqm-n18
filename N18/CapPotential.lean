import N18.Mean

/-!
# Computing the area of a spherical cap with a linear weight

The auxiliary function solves
`(1-z²) P'(z) - 2 z P(z) = 4 (z-b)₊ - (1-b)²`.
Its derivative is bounded even at the two poles.
-/

namespace N18.Radial
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def potential (b z : ℝ) :=
  if z ≤ b then -((1-b)^2)/(1-z) else (1+b)^2/(1+z) - 2

def slopeP (b z : ℝ) :=
  if z ≤ b then -((1-b)^2)/(1-z)^2 else -((1+b)^2)/(1+z)^2

variable {b : ℝ}

theorem potential_high (h : 0 ≤ b) (h' : b < 1) {z : ℝ} (hz : b ≤ z) :
    potential b z = (1+b)^2/(1+z) - 2 := by
  rcases hz.eq_or_lt with rfl | hlt
  · rw [potential,if_pos le_rfl]
    field_simp [(sub_pos.mpr h').ne',(show 1+b ≠ 0 by linarith)]
    ring
  · rw [potential,if_neg hlt.not_ge]

theorem slopeP_high (h : 0 ≤ b) (h' : b < 1) {z : ℝ} (hz : b ≤ z) :
    slopeP b z = -((1+b)^2)/(1+z)^2 := by
  rcases hz.eq_or_lt with rfl | hlt
  · rw [slopeP,if_pos le_rfl]
    field_simp [(sub_pos.mpr h').ne']
  · rw [slopeP,if_neg hlt.not_ge]

theorem potential_deriv (h : 0 ≤ b) (h' : b < 1) (z : ℝ) :
    HasDerivAt (potential b) (slopeP b z) z := by
  have left (hz : z ≤ b) :
      HasDerivAt (fun w => -((1-b)^2)/(1-w)) (slopeP b z) z := by
    rw [slopeP,if_pos hz]
    simpa using! (hasDerivAt_const z (-((1-b)^2))).div ((hasDerivAt_id' z).const_sub 1)
      (by change 1-z ≠ 0; linarith)
  have right (hz : b ≤ z) :
      HasDerivAt (fun w => (1+b)^2/(1+w) - 2) (slopeP b z) z := by
    rw [slopeP_high h h' hz]
    simpa using! ((hasDerivAt_const z ((1+b)^2)).div ((hasDerivAt_id' z).const_add 1)
      (by change 1+z ≠ 0; linarith)).sub_const 2
  rcases lt_trichotomy z b with hL|rfl|hR
  · apply (left hL.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hL] with x hx
    rw [potential,if_pos (le_of_lt hx)]
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := z)]
    refine HasDerivWithinAt.union ((left le_rfl).hasDerivWithinAt.congr ?_ ?_)
      ((right le_rfl).hasDerivWithinAt.congr ?_ ?_)
    · exact fun x hx => if_pos (show x ≤ z from hx)
    · exact if_pos le_rfl
    · exact fun _ hx => potential_high h h' hx
    · exact potential_high h h' le_rfl
  · apply (right hR.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hR] with x hx
    exact potential_high h h' (le_of_lt hx)

theorem potential_bound (h : 0 ≤ b) (h' : b < 1) (z : ℝ) :
    |potential b z| ≤ 2 := by
  rw [abs_le,potential]
  split
  · have hz : 0 < 1-z := by linarith
    rw [le_div_iff₀ hz,div_le_iff₀ hz]
    constructor <;> nlinarith
  · have hz : 0 < 1+z := by linarith
    have hn : 0 ≤ (1+b)^2/(1+z) := by positivity
    have hp : (1+b)^2/(1+z) ≤ 4 := by rw [div_le_iff₀ hz]; nlinarith
    constructor <;> linarith

theorem slopeP_bound (h : 0 ≤ b) (h' : b < 1) (z : ℝ) :
    ‖slopeP b z‖ ≤ 1 := by
  rw [Real.norm_eq_abs,slopeP]
  split
  · have hz : 0 < 1-z := by linarith
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),
      div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · have hz : 0 < 1+z := by linarith
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),
      div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem potential_lip (h : 0 ≤ b) (h' : b < 1) (z w : ℝ) :
    |potential b z - potential b w| ≤ |z-w| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (potential_deriv h h' x).hasDerivWithinAt)
      (fun x _ => slopeP_bound h h' x) (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ w) (mem_univ z)

theorem potential_equation (h : 0 ≤ b) (h' : b < 1) (z : ℝ) :
    (1-z^2) * slopeP b z - 2*z*potential b z = 4*max (z-b) 0 - (1-b)^2 := by
  rcases le_total z b with hl|hr
  · have hz : 0 < 1-z := by linarith
    rw [slopeP,potential,if_pos hl,if_pos hl,max_eq_right (sub_nonpos.mpr hl)]
    field_simp
    ring
  · have hz : 0 < 1+z := by linarith
    rw [slopeP_high h h' hr,potential_high h h' hr,max_eq_left (sub_nonneg.mpr hr)]
    field_simp
    ring

#print axioms potential_equation
end
end N18.Radial
