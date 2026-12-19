import N18.Torque

/-!
# Measuring the region where two signs differ

On a circular arc of length at most π a linear functional that is
nonzero at the first endpoint changes sign at most once. Thus the
integral of the sign difference is additive along that arc.
-/

namespace N18.Radial
open MeasureTheory Real
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def polarity (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem polarity_meas : Measurable polarity := by
  unfold polarity
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

theorem pol_dist (z w : ℝ) : |polarity z - polarity w| ≤ 2 := by
  unfold polarity
  split_ifs <;> norm_num

theorem pol_add {s t z w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : s+t ≤ π) (hz : z ≠ 0) :
    |polarity z - polarity (coord z w s)| +
      |polarity (coord z w s) - polarity (coord z w (s+t))| =
      |polarity z - polarity (coord z w (s+t))| := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  rcases ht.eq_or_lt with rfl|ht
  · simp
  have ha : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hb : 0 < sin s := sin_pos_of_pos_of_lt_pi hs (by linarith)
  have hc := sin_nonneg_of_nonneg_of_le_pi (add_nonneg hs.le ht.le) hh
  have he : sin (s+t) * coord z w s = sin t * z + sin s * coord z w (s+t) := by
    rw [coord,coord,sin_add,cos_add]
    linear_combination z * sin t * sin_sq_add_cos_sq s
  have hp (h1 : 0 ≤ z) (h3 : 0 ≤ coord z w (s+t)) : 0 ≤ coord z w s := by
    by_contra h2
    linarith only [he,mul_pos ha (lt_of_le_of_ne h1 (Ne.symm hz)),
      mul_nonneg hb.le h3,mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge h2)]
  have hn (h1 : ¬0 ≤ z) (h3 : ¬0 ≤ coord z w (s+t)) : ¬0 ≤ coord z w s := by
    intro h2
    linarith only [he,mul_neg_of_pos_of_neg ha (lt_of_not_ge h1),
      mul_neg_of_pos_of_neg hb (lt_of_not_ge h3),mul_nonneg hc h2]
  by_cases h1 : 0 ≤ z <;> by_cases h3 : 0 ≤ coord z w (s+t)
  · simp [polarity,h1,h3,hp h1 h3]
  · by_cases h2 : 0 ≤ coord z w s <;> norm_num [polarity,h1,h2,h3]
  · by_cases h2 : 0 ≤ coord z w s <;> norm_num [polarity,h1,h2,h3]
  · simp [polarity,h1,h3,hn h1 h3]

def edge (v u : Direction) (s t : ℝ) (x : E) :=
  lengthMass x * |polarity (coord (lin v x) (lin u x) s) -
    polarity (coord (lin v x) (lin u x) t)|

variable (v u : Direction)

theorem edge_int (s t : ℝ) : Integrable (edge v u s t) := by
  have hm (a : ℝ) : Measurable (fun x : E => polarity (coord (lin v x) (lin u x) a)) :=
    polarity_meas.comp (by unfold coord lin; fun_prop)
  apply (lengthMass_int.mul_const 2).mono'
  · exact (lengthMass_int.aestronglyMeasurable.mul
      (continuous_abs.measurable.comp ((hm s).sub (hm t))).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  have h0 : 0 ≤ lengthMass x := mul_nonneg (radial_nonneg x) (norm_nonneg x)
  rw [edge,Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_abs]
  exact mul_le_mul_of_nonneg_left (pol_dist _ _) h0

def spanCost (v u : Direction) (s : ℝ) := ∫ x, edge v u 0 s x

theorem span_eq (hu : dot u v = 0) (s t : ℝ) :
    ∫ x, edge v u s (s+t) x = spanCost v u t := by
  obtain ⟨L,hL⟩ := rotate_pair v u hu s
  unfold spanCost
  rw [← change_var L (edge v u 0 t)]
  refine integral_congr_ae (ae_of_all _ (fun x => ?_))
  have hcoord (a b : ℝ) :
      coord (coord a b s) (coord b (-a) s) t = coord a b (s+t) := by
    simp only [coord,sin_add,cos_add]
    ring
  simp only [edge,coord_zero,(hL x).1,(hL x).2,hcoord,lengthMass,radial,L.norm_map]

theorem span_add (hu : dot u v = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hh : s+t ≤ π) :
    spanCost v u s + spanCost v u t = spanCost v u (s+t) := by
  rw [← span_eq v u hu s t,spanCost,← integral_add (edge_int v u 0 s) (edge_int v u s (s+t))]
  apply integral_congr_ae
  filter_upwards [ae_ne_zero v] with x hx
  simp only [edge,coord_zero,← mul_add,pol_add hs ht hh hx]

theorem span_pi : spanCost v u π = 4 * total pole := by
  have h : spanCost v u π = ∫ x, lengthMass x * 2 := by
    apply integral_congr_ae
    filter_upwards [ae_ne_zero v] with x hx
    simp only [edge,coord,cos_pi,sin_pi,neg_one_mul,zero_mul,add_zero]
    rcases hx.lt_or_gt with h|h
    · norm_num [polarity,h.not_ge,h.le]
    · norm_num [polarity,h.le,h.not_ge]
  rw [h,integral_mul_const,meanLength]
  ring

#print axioms span_add
end
end N18.Radial
