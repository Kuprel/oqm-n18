import N18.Arc

namespace N18.Radial
open MeasureTheory Real
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

variable (v u : Direction) (hu : dot u v = 0)
include hu

theorem span_mon {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ π) :
    spanCost v u s ≤ spanCost v u t := by
  have h := span_add v u hu hs (sub_nonneg.mpr hst) (by linarith : s + (t-s) ≤ π)
  rw [add_sub_cancel] at h
  rw [← h]
  apply le_add_of_nonneg_right
  exact integral_nonneg (fun x => mul_nonneg
    (mul_nonneg (radial_nonneg x) (norm_nonneg x)) (abs_nonneg _))

theorem span_nat {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : n*s ≤ π) :
    spanCost v u (n*s) = n * spanCost v u s := by
  induction n with
  | zero => simp [spanCost,edge]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    rw [Nat.cast_succ,add_mul,one_mul,← span_add v u hu (by positivity) hs hn,
      ih (by linarith)]
    ring

theorem span_rat {n m : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (hm : m ≤ n)
    (ha : s ≤ m * (π/n)) :
    spanCost v u s ≤ (m:ℝ)/n * (4 * total pole) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (n:ℝ)*(π/n) = π := mul_div_cancel₀ _ hn'.ne'
  have hp : 0 ≤ π / (n:ℝ) := by positivity
  have hmax : (m:ℝ)*(π/n) ≤ π :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hp).trans_eq ht
  have hc := span_nat v u hu hp n ht.le
  rw [ht,span_pi] at hc
  refine (span_mon v u hu hs ha hmax).trans_eq ?_
  rw [span_nat v u hu hp m hmax, hc]
  field_simp

omit hu
def discrepancy (v w : Direction) (x : E) :=
  lengthMass x * |polarity (lin v x) - polarity (lin w x)|

theorem discrepancy_int (v w : Direction) : Integrable (discrepancy v w) := by
  apply (lengthMass_int.mul_const 2).mono'
  · have hm (a : Direction) : Measurable (fun x => polarity (lin a x)) :=
      polarity_meas.comp (continuous_lin a).measurable
    exact lengthMass_int.aestronglyMeasurable.mul
      (continuous_abs.measurable.comp ((hm v).sub (hm w))).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have h0 : 0 ≤ lengthMass x := mul_nonneg (radial_nonneg x) (norm_nonneg x)
  rw [discrepancy,Real.norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_abs]
  exact mul_le_mul_of_nonneg_left (pol_dist _ _) h0

theorem span_direction (v w : Direction) {a : ℝ}
    (ha : 0 < a) (hp : a < π) (hc : cos a = dot v w) :
    ∃ u : Direction, dot u v = 0 ∧ ∀ x, lin w x = coord (lin v x) (lin u x) a := by
  have hs := sin_pos_of_pos_of_lt_pi ha hp
  have hu : ((w.x-cos a*v.x)/sin a)^2 +
      ((w.y-cos a*v.y)/sin a)^2 + ((w.z-cos a*v.z)/sin a)^2 = 1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,div_eq_iff (by positivity)]
    unfold dot at hc
    linear_combination w.unit + (cos a)^2 * v.unit +
      2*cos a*hc - sin_sq_add_cos_sq a
  let u : Direction :=
    ⟨(w.x-cos a*v.x)/sin a,(w.y-cos a*v.y)/sin a,(w.z-cos a*v.z)/sin a,hu⟩
  refine ⟨u,?_,?_⟩
  · unfold dot at hc
    simp only [dot,u]
    field_simp
    linear_combination -hc - cos a * v.unit
  · intro x
    simp [lin,coord,u,vec,PiLp.inner_apply,Fin.sum_univ_succ]
    field_simp
    ring

theorem discrepancy_bound (v w : Direction) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hvw : -1 < dot v w) (hd : cos (m * (π / n)) ≤ dot v w) :
    ∫ x, discrepancy v w x ≤ (m:ℝ)/n * (4 * total pole) := by
  let a := arccos (dot v w)
  have ha : 0 ≤ a := arccos_nonneg _
  have hc : cos a = dot v w := cos_arccos (dot_bounds v w).1 (dot_bounds v w).2
  have hp : a < π := lt_of_le_of_ne (arccos_le_pi _) (by
    intro h
    rw [h,cos_pi] at hc
    linarith)
  have hab : a ≤ m * (π/n) := by
    by_contra! h
    have he := cos_lt_cos_of_nonneg_of_le_pi (by positivity) hp.le h
    rw [hc] at he
    linarith
  rcases ha.eq_or_lt with hz|ha
  · have eq : vec v = vec w := by
      have he : ‖vec v - vec w‖^2 = 0 := by
        rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
          real_inner_comm (vec w),vec_inner,vec_inner,vec_inner,dot_self,dot_self]
        rw [← hz,cos_zero] at hc
        unfold dot at hc ⊢
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    simp only [discrepancy,lin,eq,sub_self,abs_zero,mul_zero,integral_zero]
    have := total_pos pole
    positivity
  · obtain ⟨a',h1,h2⟩ := span_direction v w ha hp hc
    have he : discrepancy v w = edge v a' 0 a := by
      funext x
      simp only [discrepancy,edge,coord_zero,h2]
    rw [he]
    exact span_rat v a' h1 hn ha.le hm hab

#print axioms discrepancy_bound
end
end N18.Radial
