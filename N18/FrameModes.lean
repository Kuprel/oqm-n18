import N18.FrameOrbit
import N18.FrameHex

/-!
# Angular averaging in degree five

On the stabilizer of one vector a six-point average integrates these
polynomials exactly. This avoids assuming any facts about spherical harmonics.
-/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

theorem at_pole (q : E) {F : E → ℝ} (hF : Continuous F)
    {x : E} (hx : ‖x‖ = 1) :
    avg F (zon q) x (vec pole) =
      zonal 1 ⟪x,vec pole⟫_ℝ * avg F (zon q) (vec pole) (vec pole) := by
  let t := ⟪x,vec pole⟫_ℝ
  have ht : |t| ≤ 1 := by simpa [hx,vec_norm,t] using abs_real_inner_le_norm x (vec pole)
  have ht' : 0 ≤ 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
  let h := Real.sqrt (1-t^2)
  let k := Real.sqrt (3*h^2)
  have hh : h^2 = 1-t^2 := Real.sq_sqrt ht'
  have hk : k^2 = 3*h^2 := Real.sq_sqrt (by positivity)
  let f (r s : ℝ) := score F (zon q) (node t r s) (vec pole)
  have hi (r s : ℝ) : Integrable (f r s) uniform := score_int hF (zon_cont q) _ _
  have he (r s : ℝ) (hrs : r^2+s^2=1-t^2) :
      (∫ R, f r s R ∂uniform) = avg F (zon q) x (vec pole) :=
    same_circle F (zon q) ((node_norm _ _ _ hrs).trans hx.symm) (node_pole t r s)
  have hp : (fun R => f h 0 R + f (-h) 0 R +
        (f (h/2) (k/2) R + f (-(h/2)) (-(k/2)) R) +
        (f (h/2) (-(k/2)) R + f (-(h/2)) (k/2) R)) =
      (fun R => (6*zonal 1 t) * score F (zon q) (vec pole) (vec pole) R) := by
    funext R
    simp only [f,score,← add_mul,six_nodes R q t h k hh hk]
    ring
  have hp' := congrArg (fun g : Frame → ℝ => ∫ R, g R ∂uniform) hp
  erw [integral_add (((hi _ _).add (hi _ _)).add ((hi _ _).add (hi _ _))) ((hi _ _).add (hi _ _)),
    integral_add ((hi _ _).add (hi _ _)) ((hi _ _).add (hi _ _)),
    integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _),
    integral_const_mul] at hp'
  rw [he _ _ (by linarith only [hh]),he _ _ (by linarith only [hh]),
    he _ _ (by linarith only [hh,hk]),he _ _ (by linarith only [hh,hk]),
    he _ _ (by linarith only [hh,hk]),he _ _ (by linarith only [hh,hk])] at hp'
  unfold avg at *
  unfold t at hp'
  linarith only [hp']

theorem zon_mode (q : E) : Mode (zonal 1) (zon q) := by
  refine ⟨zon_cont q,fun F hF x y hx hy => ?_⟩
  let L := (ℝ ∙ (y - vec pole))ᗮ.reflection
  have h : L y = vec pole := Submodule.reflection_sub (hy.trans (vec_norm _).symm)
  have hi := L.inner_map_map x y
  rw [h] at hi
  rw [← rotate_inputs F (zon q) L x y,← rotate_inputs F (zon q) L y y,h,← hi]
  exact at_pole q hF ((L.norm_map _).trans hx)

def wave (x : E) := fifth (lin first x) (lin second x)

theorem wave_mode : Mode (zonal 1) wave := by
  let e (t : ℝ) := vec first + t • vec second
  have he (t : ℝ) : ‖e t‖^2 = 1+t^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [e,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner,dot,first,second]
    ring
  have hq (t : ℝ) (x : E) : zon (e t) x =
      zonal (1+t^2) (lin first x + t * lin second x) := by
    unfold zon
    rw [he,real_inner_comm]
    simp only [e,lin,inner_add_left,real_inner_smul_left]
  have hu := (((zon_mode (e 0)).scale 60).add
    (((zon_mode (e 1)).add (zon_mode (e (-1)))).scale (-20))).add
      (((zon_mode (e 2)).add (zon_mode (e (-2)))).scale 2)
  convert hu.scale (1/189) using 1
  funext x
  rw [wave,fifth_zonal]
  simp only [hq]
  ring_nf

def linearPart (x : E) := lin pole x

def correction (a : ℝ) (x : E) := -1/8 * zon (vec pole) x + a * wave x

def twist (a : ℝ) (x : E) := linearPart x + correction a x

theorem correction_mode (a : ℝ) : Mode (zonal 1) (correction a) :=
  ((zon_mode (vec pole)).scale (-1/8)).add (wave_mode.scale a)

theorem twist_cont (a : ℝ) : Continuous (twist a) :=
  (continuous_lin pole).add (correction_mode a).1

#print axioms wave_mode
end
end N18.Frames
