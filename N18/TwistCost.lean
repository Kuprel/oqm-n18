import N18.TwistTable
import N18.Defect

/-!
# A uniform estimate on the density of a steered mixture

The two linear parts combine to the fixed marginal. This also handles the
case where the two nonlinear terms have the same sign.
-/
namespace N18.Frames
open N18.Radial MeasureTheory Set
open scoped RealInnerProductSpace Classical
noncomputable section

theorem legendre_bound {z : ℝ} (hz : |z| ≤ 1) : |zonal 1 z| ≤ 1 := by
  have aux (t : ℝ) (ht : t ≤ 1) : zonal 1 t ≤ 1 := by
    have hi : 0 ≤ 63*t^4+63*t^3-7*t^2-7*t+8 := by
      linarith only [sq_nonneg (t^2+t/2-1/4),sq_nonneg (t+1/2)]
    unfold zonal
    linarith only [mul_nonneg (sub_nonneg.mpr ht) hi]
  refine abs_le.mpr ⟨?_,aux z ((le_abs_self _).trans hz)⟩
  have hi := aux (-z) ((neg_le_abs _).trans hz)
  unfold zonal at hi ⊢
  linarith only [hi]

theorem correction_bound {a : ℝ} (ha : |a| ≤ 4/15) {x : E} (hx : ‖x‖ = 1) :
    |twist a x - lin pole x| ≤ 47/120 := by
  have hz := legendre_bound ((lin_bound pole _).trans_eq hx)
  have ht : lin first x ^ 2 + lin second x ^ 2 ≤ 1 := by
    linarith only [lin_square x,sq_nonneg (lin pole x),congrArg (· ^ 2) hx]
  have hu : |fifth (lin first x) (lin second x)| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    have h5 := pow_le_pow_left₀ (by positivity) ht 5
    linarith only [h5,fifth_sq (lin first x) (lin second x),sq_nonneg (fifth (lin second x) (lin first x))]
  rw [twist_eq,profile,show ∀ z f : ℝ, z-zonal 1 z/8 + a*f - z = a*f-zonal 1 z/8 from
    fun z f => by ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith only [mul_le_mul ha hu (abs_nonneg _) (by norm_num),hz]

variable {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction)

theorem steer_mean :
    prior p u true • vec (steer hp hq u true) +
    prior p u false • vec (steer hp hq u false) = bias p • vec pole := by
  have ht := (den_pos hp hq u true).ne'
  have hf := (den_pos hp hq u false).ne'
  ext i
  fin_cases i <;>
    simp [prior,vec,pole,steer,sign] <;> field_simp <;> ring

theorem field_mean {a : ℝ} (ha : |a| ≤ 4/15) (R : Frame) :
    |prior p u true * field a (steer hp hq u true) R +
      prior p u false * field a (steer hp hq u false) R| ≤ bias p + 47/120 := by
  let V (b : Bool) := pull R (vec (steer hp hq u b))
  have hv (b : Bool) : ‖V b‖ = 1 := (R.symm.norm_map _).trans (vec_norm _)
  have hm : prior p u true * lin pole (V true) +
      prior p u false * lin pole (V false) = bias p * lin pole (pull R (vec pole)) := by
    have he := congrArg (fun x => lin pole (R.symm x)) (steer_mean hp hq u)
    simpa only [lin,map_add,map_smul,inner_add_right,real_inner_smul_right,V,pull] using he
  have h0 := (lin_bound pole (pull R (vec pole))).trans_eq ((R.symm.norm_map _).trans (vec_norm _))
  have h1 (b : Bool) := mul_le_mul_of_nonneg_left (correction_bound ha (hv b))
    (show 0 ≤ prior p u b from div_nonneg (den_pos hp hq u b).le (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left h0 (bias_pos hp).le
  unfold field
  change |prior p u true * twist a (V true) + prior p u false * twist a (V false)| ≤ _
  rw [abs_le]
  constructor
  · linarith only [h1 true,h1 false,hm,h2,prior_add p u,
      mul_le_mul_of_nonneg_left (neg_le_abs (lin pole (pull R (vec pole)))) (bias_pos hp).le,
      mul_le_mul_of_nonneg_left (neg_le_abs (twist a (V true) - lin pole (V true)))
        (show 0 ≤ prior p u true from div_nonneg (den_pos hp hq u true).le (by norm_num)),
      mul_le_mul_of_nonneg_left (neg_le_abs (twist a (V false) - lin pole (V false)))
        (show 0 ≤ prior p u false from div_nonneg (den_pos hp hq u false).le (by norm_num))]
  · linarith only [h1 true,h1 false,hm,h2,prior_add p u,
      mul_le_mul_of_nonneg_left (le_abs_self (lin pole (pull R (vec pole)))) (bias_pos hp).le,
      mul_le_mul_of_nonneg_left (le_abs_self (twist a (V true) - lin pole (V true)))
        (show 0 ≤ prior p u true from div_nonneg (den_pos hp hq u true).le (by norm_num)),
      mul_le_mul_of_nonneg_left (le_abs_self (twist a (V false) - lin pole (V false)))
        (show 0 ≤ prior p u false from div_nonneg (den_pos hp hq u false).le (by norm_num))]

#print axioms field_mean
end
end N18.Frames
