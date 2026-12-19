import N18.Mean

/-!
# Second moments for the same rotation-invariant weight
-/
namespace N18.Radial
open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def squareMass (u : Direction) (x : E) := radial x * (lin u x)^2 / ‖x‖

theorem squareMass_int (u : Direction) : Integrable (squareMass u) := by
  apply lengthMass_int.mono'
  · apply Measurable.aestronglyMeasurable
    unfold squareMass lin radial
    fun_prop
  refine ae_of_all _ fun x => ?_
  by_cases h : x = 0
  · simp [h,squareMass,lengthMass]
  have hx := norm_pos_iff.mpr h
  have lin2 : lin u x ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr (by simpa using lin_bound u x)
  rw [Real.norm_eq_abs,squareMass,abs_of_nonneg
    (div_nonneg (mul_nonneg (radial_nonneg _) (sq_nonneg _)) hx.le),div_le_iff₀ hx]
  unfold lengthMass
  exact (mul_le_mul_of_nonneg_left lin2 (radial_nonneg _)).trans_eq (by ring)

theorem squareMass_eq (u v : Direction) :
    ∫ x, squareMass u x = ∫ x, squareMass v x := by
  let L := (ℝ ∙ (vec u - vec v))ᗮ.reflection
  have he : L (vec u) = vec v := Submodule.reflection_sub ((vec_norm u).trans (vec_norm v).symm)
  rw [← change_var L (squareMass v)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [squareMass,radial,lin,L.norm_map,← he,L.inner_map_map]

theorem secondMoment : ∫ x, squareMass pole x = 2 * total pole / 3 := by
  have hs (x : E) :
      squareMass first x + squareMass second x + squareMass pole x = lengthMass x := by
    unfold squareMass lengthMass
    rw [← add_div,← add_div,← mul_add,← mul_add,lin_square]
    by_cases h : x = 0
    · simp [h]
    · field_simp [(norm_pos_iff.mpr h).ne']
  have h1 : Integrable (fun x => squareMass first x + squareMass second x) :=
    (squareMass_int first).add (squareMass_int second)
  have hi := meanLength
  simp_rw [← hs] at hi
  rw [integral_add h1 (squareMass_int pole),integral_add (squareMass_int first)
    (squareMass_int second),squareMass_eq first pole,squareMass_eq second pole] at hi
  linarith

#print axioms secondMoment
end
end N18.Radial
