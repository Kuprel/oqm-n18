import N18.Frames
import N18.Arc

/-!
# Pairing an angular weight with a binary reply

The same frame is used at both inputs. The resulting two-point function
depends on their norms and inner product.
-/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def score (F g : E → ℝ) (x y : E) (R : Frame) :=
  g (pull R x) * polarity (F (pull R y))

def avg (F g : E → ℝ) (x y : E) := ∫ R, score F g x y R ∂uniform

variable {F f g : E → ℝ}

theorem score_int (hF : Continuous F) (hg : Continuous g) (x y : E) :
    Integrable (score F g x y) uniform := by
  have ht := hg.comp (pull_const x)
  have hu := hF.comp (pull_const y)
  apply (ht.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
    (ht.measurable.mul (polarity_meas.comp hu.measurable)).aestronglyMeasurable
  refine ae_of_all _ fun R => ?_
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,Function.comp_apply,polarity]
  split <;> simp

theorem rotate_inputs (F g : E → ℝ) (L : Frame) (x y : E) :
    avg F g (L x) (L y) = avg F g x y := by
  rw [avg,← change L]
  simp only [score,pull_eq,L.symm_apply_apply]
  rfl

theorem same_circle (F g : E → ℝ) {x x' y : E}
    (hx : ‖x‖ = ‖x'‖) (he : ⟪x,y⟫_ℝ = ⟪x',y⟫_ℝ) :
    avg F g x y = avg F g x' y := by
  let L := (ℝ ∙ (x-x'))ᗮ.reflection
  have h1 : L x = x' := Submodule.reflection_sub hx
  have h2 : L y = y := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left,he,sub_self]))
  rw [← rotate_inputs F g L x y,h1,h2]

theorem diag_eq (F g : E → ℝ) {x y : E} (hx : ‖x‖ = ‖y‖) :
    avg F g x x = avg F g y y := by
  let L := (ℝ ∙ (x-y))ᗮ.reflection
  have h1 : L x = y := Submodule.reflection_sub hx
  rw [← rotate_inputs F g L x x,h1]

theorem avg_add (hF : Continuous F) (hf : Continuous f) (hg : Continuous g) (x y : E) :
    avg F (fun z => f z + g z) x y = avg F f x y + avg F g x y := by
  unfold avg
  rw [← integral_add (score_int hF hf x y) (score_int hF hg x y)]
  simp only [score,add_mul]

theorem avg_mul (F g : E → ℝ) (k : ℝ) (x y : E) :
    avg F (fun z => k * g z) x y = k * avg F g x y := by
  unfold avg score
  simp only [mul_assoc,integral_const_mul]

def Mode (L : ℝ → ℝ) (g : E → ℝ) : Prop :=
  Continuous g ∧ ∀ F : E → ℝ, Continuous F → ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    avg F g x y = L ⟪x,y⟫_ℝ * avg F g y y

variable {L : ℝ → ℝ}

theorem Mode.add (hf : Mode L f) (hg : Mode L g) :
    Mode L (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, fun F hF x y hx hy => ?_⟩
  rw [avg_add hF hf.1 hg.1,avg_add hF hf.1 hg.1, hf.2 F hF _ _ hx hy,hg.2 F hF _ _ hx hy,mul_add]

theorem Mode.scale (hg : Mode L g) (k : ℝ) :
    Mode L (fun z => k * g z) := by
  refine ⟨continuous_const.mul hg.1,fun F hF x y hx hy => ?_⟩
  rw [avg_mul,avg_mul,hg.2 F hF _ _ hx hy,mul_left_comm]

theorem first_mode (u : Direction) : Mode id (lin u) := by
  refine ⟨continuous_lin u,fun F hF x y hx hy => ?_⟩
  let R := (ℝ ∙ y).reflection
  have h : R y = y := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self _)
  have hl : avg F (lin u) (R x) y = avg F (lin u) x y := by
    simpa only [h] using rotate_inputs F (lin u) R x y
  have he : ∀ (S : Frame), score F (lin u) (R x) y S + score F (lin u) x y S =
      (2*⟪x,y⟫_ℝ) * score F (lin u) y y S := by
    intro S
    simp only [score,lin,pull,R,Submodule.reflection_singleton_apply,RCLike.ofReal_real_eq_id,
      id_eq,hy,one_pow,div_one,two_smul ℕ,map_sub,map_add,map_smul,inner_sub_right,inner_add_right,
      real_inner_smul_right,real_inner_comm y x]
    ring
  have ha := score_int hF (continuous_lin u)
  change (∫ S, score F (lin u) (R x) y S ∂uniform) = _ at hl
  have ht := integral_add (ha (R x) y) (ha x y)
  rw [show (fun S => score F (lin u) (R x) y S + score F (lin u) x y S) =
      (fun S => (2*⟪x,y⟫_ℝ) * score F (lin u) y y S) from funext he,integral_const_mul] at ht
  unfold avg at *
  simp only [id_eq]
  linarith

#print axioms first_mode
end
end N18.Frames
