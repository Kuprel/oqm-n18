import N18.FrameModes
import N18.Balance
import N18.FifthBound

/-!
# A bounded family of angular responses

The response is the sign of a degree-five polynomial. Averaging over
frames leaves only the linear and degree-five Legendre polynomials.
-/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section

theorem prof_cont : Continuous profile := by
  unfold profile zonal
  fun_prop

theorem twist_eq (a : ℝ) (x : E) :
    twist a x = profile (lin pole x) + a * fifth (lin first x) (lin second x) := by
  unfold twist linearPart correction profile wave zon
  rw [vec_norm,one_pow,real_inner_comm]
  unfold lin
  ring

theorem twist_bound {x : E} {a : ℝ} (hx : ‖x‖ = 1) (ha : |a| ≤ 1/2) :
    |twist a x| ≤ 183/200 := by
  rw [twist_eq]
  exact profile_fifth_bound (by rw [lin_square,hx,one_pow]) ha

def mass (a : ℝ) := ∫ R, |twist a (sample R)| ∂uniform
def residual (a : ℝ) := avg (twist a) (correction a) (vec pole) (vec pole)

theorem charge_law (a : ℝ) {x : E} (hx : ‖x‖ = 1) :
    avg (twist a) (twist a) x x = mass a := by
  rw [diag_eq _ _ (hx.trans (vec_norm pole).symm),mass,pushpull (twist_cont a).abs]
  unfold avg score
  apply integral_congr_ae
  refine ae_of_all _ fun R => ?_
  change twist a (pull R (vec pole)) * polarity _ = |twist a (pull R (vec pole))|
  unfold polarity
  split
  · rename_i h
    rw [mul_one,abs_of_nonneg h]
  · rename_i h
    rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]

theorem mixed_law (a : ℝ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    avg (twist a) (twist a) x y = ⟪x,y⟫_ℝ * mass a +
      (zonal 1 ⟪x,y⟫_ℝ - ⟪x,y⟫_ℝ) * residual a := by
  have ht (v : E) : avg (twist a) (twist a) v y = avg (twist a) (lin pole) v y +
      avg (twist a) (correction a) v y :=
    avg_add (twist_cont a) (continuous_lin pole) (correction_mode a).1 _ _
  rw [ht,(first_mode pole).2 _ (twist_cont a) _ _ hx hy,
    (correction_mode a).2 _ (twist_cont a) _ _ hx hy,← charge_law a hy,ht,
    residual,← diag_eq _ _ (hy.trans (vec_norm pole).symm),id_eq]
  ring

theorem remainder_lower (a : ℝ) : mass a - 1/2 ≤ residual a := by
  have hl := score_int (twist_cont a) (continuous_lin pole) (vec pole) (vec pole)
  have hn : Integrable (fun R => |lin pole (pull R (vec pole))|) uniform :=
    continuous_integrable ((continuous_lin pole).comp (pull_const (vec pole))).abs
  have he : avg (twist a) (twist a) (vec pole) (vec pole) =
      avg (twist a) (lin pole) (vec pole) (vec pole) + residual a :=
    avg_add (twist_cont a) (continuous_lin pole) (correction_mode a).1 _ _
  rw [charge_law _ (vec_norm _)] at he
  have hf (R : Frame) : score (twist a) (lin pole) (vec pole) (vec pole) R ≤
      |lin pole (pull R (vec pole))| := by
    unfold score polarity
    split
    · rw [mul_one]; exact le_abs_self _
    · rw [mul_neg_one]; exact neg_le_abs _
  have hij := integral_mono hl hn hf
  rw [← pushpull (continuous_lin pole).abs] at hij
  change avg (twist a) (lin pole) (vec pole) (vec pole) ≤ (∫ R, |zed R| ∂uniform) at hij
  rw [abs_mean] at hij
  linarith

#print axioms mixed_law
end
end N18.Frames
