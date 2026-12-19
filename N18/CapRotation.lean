import N18.CapPotential

namespace N18.Radial
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def turnP (b : ℝ) (u : Direction) (t : ℝ) (x : E) :=
  radial x * (coord (lin u x) (-lin pole x) t *
    potential b (coord (lin pole x) (lin u x) t / ‖x‖))

def driftP (b : ℝ) (u : Direction) (x : E) :=
  radial x * ((-lin pole x) * potential b (lin pole x / ‖x‖) +
    lin u x * (slopeP b (lin pole x / ‖x‖) * (lin u x / ‖x‖)))

variable {b : ℝ} (h : 0 ≤ b) (h' : b < 1)
include h h'

theorem turnP_int (u : Direction) : Integrable (turnP b u 0) := by
  have hc : Continuous (potential b) := continuous_iff_continuousAt.mpr fun x =>
    (potential_deriv h h' x).continuousAt
  apply ((int_charge u).abs.mul_const 2).mono'
  · apply Measurable.aestronglyMeasurable
    unfold turnP coord lin radial
    fun_prop
  refine ae_of_all _ fun x => ?_
  simp only [turnP,coord_zero,Real.norm_eq_abs,charge,← mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (potential_bound h h' _) (by positivity)

theorem turnP_deriv (u : Direction) (x : E) :
    HasDerivAt (fun t => turnP b u t x) (driftP b u x) 0 := by
  have hr := (potential_deriv h h' _).comp 0
    ((coord_deriv (lin pole x) (lin u x)).div_const ‖x‖)
  simpa only [coord_zero,driftP,Function.comp_def] using!
    (((coord_deriv (lin u x) (-lin pole x)).mul hr).const_mul (radial x))

theorem turnP_lip (u : Direction) (x : E) (t : ℝ) :
    |turnP b u t x - turnP b u 0 x| ≤ 6 * |t| * lengthMass x := by
  by_cases h0 : x = 0
  · simp [h0,turnP,coord,lin,lengthMass]
  have hr := norm_pos_iff.mpr h0
  let z := lin pole x
  let y := lin u x
  let Z := coord z y t
  let Y := coord y (-z) t
  have hz : |z| ≤ ‖x‖ := lin_bound _ _
  have hy : |y| ≤ ‖x‖ := lin_bound _ _
  have hZ : |Z-z| ≤ 2 * |t| * ‖x‖ := coord_dist hz hy t
  have hY : |Y-y| ≤ 2 * |t| * ‖x‖ := coord_dist hy (by simpa using hz) t
  have ha : |(Y-y) * potential b (Z / ‖x‖)| ≤ 4 * |t| * ‖x‖ := by
    rw [abs_mul]
    linarith only [mul_le_mul hY (potential_bound h h' (Z / ‖x‖))
      (abs_nonneg _) (by positivity)]
  have hb : |y * (potential b (Z / ‖x‖) - potential b (z / ‖x‖))| ≤ 2 * |t| * ‖x‖ := by
    rw [abs_mul]
    refine le_trans (mul_le_mul hy (potential_lip h h' _ _) (abs_nonneg _) hr.le) ?_
    rw [← sub_div,abs_div,abs_norm,mul_div_cancel₀ _ hr.ne']
    exact hZ
  simp only [turnP,coord_zero,← mul_sub,abs_mul,abs_of_nonneg (radial_nonneg _),lengthMass]
  change radial x * |Y * potential b (Z / ‖x‖) - y * potential b (z / ‖x‖)| ≤ _
  rw [show Y * potential b (Z / ‖x‖) - y * potential b (z / ‖x‖) =
      (Y-y) * potential b (Z / ‖x‖) +
      y * (potential b (Z / ‖x‖) - potential b (z / ‖x‖)) by ring]
  rw [mul_left_comm (6 * |t|)]
  apply mul_le_mul_of_nonneg_left _ (radial_nonneg _)
  exact (abs_add_le _ _).trans (by linarith only [ha,hb])

omit h h' in
theorem turnP_eq (b : ℝ) (u : Direction) (hu : dot u pole = 0) (t : ℝ) :
    ∃ L : E ≃ₗᵢ[ℝ] E, turnP b u t = turnP b u 0 ∘ L := by
  obtain ⟨L,hL⟩ := rotate u hu t
  refine ⟨L,?_⟩
  funext x
  simp only [Function.comp_apply,turnP,coord_zero,radial,L.norm_map,(hL x).1,(hL x).2]

#print axioms turnP_deriv
end
end N18.Radial
