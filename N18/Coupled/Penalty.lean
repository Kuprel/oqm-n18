import N18.Coupled.Test

/-! # Convexity of the two costs after adding a function with known integral

For a piecewise affine function f, a correction C bounds the absolute
difference between f on a chord and the chord joining its endpoint values.
This works for either sign of a coefficient. The finite polygon includes
all breakpoints of the correction, so its trapezoid sum is exact.
-/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

def Controls (f C : ℝ → ℝ → ℝ) : Prop :=
  ∀ z z' x y : ℝ, 0 ≤ x → 0 ≤ y → x+y=1 →
    |x * f 1 z + y * f 1 z' - f 1 (x*z+y*z')| ≤ x*C 1 z+y*C 1 z'-C 1 (x*z+y*z')

namespace Controls
variable {f C g B : ℝ → ℝ → ℝ} {c k : ℝ}

theorem add (h : Controls f C) (h' : Controls g B) :
    Controls (fun L Z => f L Z + g L Z) (fun L Z => C L Z + B L Z) := by
  intro z z' x y hx hy he
  have t := h z z' x y hx hy he
  have u := h' z z' x y hx hy he
  simp only [abs_le] at t u ⊢
  constructor <;> linarith only [t.1,t.2,u.1,u.2]

theorem sub (h : Controls f C) (h' : Controls g B) :
    Controls (fun L Z => f L Z - g L Z) (fun L Z => C L Z + B L Z) := by
  intro z z' x y hx hy he
  have t := h z z' x y hx hy he
  have u := h' z z' x y hx hy he
  simp only [abs_le] at t u ⊢
  constructor <;> linarith only [t.1,t.2,u.1,u.2]

theorem scale (h : Controls f C) (c k : ℝ) (hc : |c| ≤ k) :
    Controls (fun L Z => c*f L Z) (fun L Z => k*C L Z) := by
  intro z z' x y hx hy he
  have hb := mul_le_mul hc (h z z' x y hx hy he)
    (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [← abs_mul] at hb
  rw [show x*(c*f 1 z)+y*(c*f 1 z')-c*f 1 (x*z+y*z') =
    c*(x*f 1 z+y*f 1 z'-f 1 (x*z+y*z')) by ring]
  linarith only [hb]

theorem shrink (h : Controls f C) (hc : |c| ≤ 1) :
    Controls (fun L Z => c*f L Z) C := by
  simpa only [one_mul] using h.scale c 1 hc

theorem line (a b : ℝ) : Controls (fun L Z => a*L+b*Z) (fun _ _ => 0) := by
  intro z z' x y hx hy he
  rw [show x*(a*1+b*z)+y*(a*1+b*z')-(a*1+b*(x*z+y*z'))=0 by linear_combination a*he]
  simp

theorem ramp (t : ℝ) : Controls (kink t) (kink t) := by
  intro z z' x y hx hy he
  rw [abs_of_nonneg]
  apply sub_nonneg.mpr
  unfold kink
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (z-t*1) 0) hx,
      mul_le_mul_of_nonneg_left (le_max_left (z'-t*1) 0) hy,congrArg (· * t) he]
  · exact add_nonneg (mul_nonneg hx (le_max_right _ _)) (mul_nonneg hy (le_max_right _ _))

end Controls

def PN (L Z : ℝ) := 5*kink 0.228 L Z
def PF (L Z : ℝ) := 2*(PN L Z+30*kink 0.287 L Z+30*kink 0.327 L Z)
def PH (L Z : ℝ) := 10*kink 0.2 L Z + 10*kink 0.4 L Z + 10*kink 0.6 L Z + 10*kink 0.8 L Z
def penN (L Z : ℝ) := PN L Z + PN L Z + PF L Z
def penS (L Z : ℝ) := kink 0.5 L Z + PH L Z
def penalty (L Z : ℝ) := penN L Z + penS L Z

theorem Q_control : Controls Q PN := by
  simpa only [zero_mul,zero_add] using!
    (Controls.line 0 4.51505248).sub ((Controls.ramp 0.228).scale 4.22 5 (by norm_num))

theorem F_control : Controls F PF := by
  apply Controls.scale (c:=1.249) (k:=2) _ (by norm_num)
  apply Controls.add
  · apply Controls.sub
    · exact Q_control.shrink (by norm_num)
    exact (Controls.ramp 0.287).scale 26.466054024 30 (by norm_num)
  exact (Controls.ramp 0.327).scale 26.171001544 30 (by norm_num)

theorem N_control (c : ℝ) : Controls (N c) PN := by
  have h := ((Controls.line 0.228 (-1)).add (Controls.ramp 0.228)).scale 4.31 5 (by norm_num)
  simpa only [neg_one_mul,← sub_eq_add_neg,zero_mul,zero_add,add_zero] using!
    h.add (Controls.line 0 (c-0.2))

theorem S_control (c : ℝ) : Controls (S c) (kink 0.5) := by
  have he : S c = fun L Z => (1-2*0.009620416)*L+(0.009620416-c)*Z+
      0.019240832*kink 0.5 L Z := by funext L Z; unfold S; ring
  rw [he]
  simpa only [zero_add] using (Controls.line (1-2*0.009620416) (0.009620416-c)).add
    ((Controls.ramp 0.5).shrink (c:=0.019240832) (by norm_num))

theorem H_control : Controls H PH := by
  have h := (((Controls.line 0.72 (-4.35)).add
    ((Controls.ramp 0.2).scale 6.325 10 (by norm_num))).sub
    ((Controls.ramp 0.4).scale 2.875 10 (by norm_num))).sub
    ((Controls.ramp 0.6).scale 1.065 10 (by norm_num))
  simpa only [neg_mul,← sub_eq_add_neg,zero_add] using!
    h.add ((Controls.ramp 0.8).scale 1.685 10 (by norm_num))

theorem meanPenalty : Mean penalty 40.92378 := by
  have hQ := (Mean.ramp 0.228 (by norm_num) (by norm_num)).mul 5
  have hF := ((hQ.add ((Mean.ramp 0.287 (by norm_num) (by norm_num)).mul 30)).add
    ((Mean.ramp 0.327 (by norm_num) (by norm_num)).mul 30)).mul 2
  have hH := ((((Mean.ramp 0.2 (by norm_num) (by norm_num)).mul 10).add
    ((Mean.ramp 0.4 (by norm_num) (by norm_num)).mul 10)).add
    ((Mean.ramp 0.6 (by norm_num) (by norm_num)).mul 10)).add
    ((Mean.ramp 0.8 (by norm_num) (by norm_num)).mul 10)
  apply (((hQ.add hQ).add hF).add
    ((Mean.ramp 0.5 (by norm_num) (by norm_num)).add hH)).changeValue
  norm_num

#print axioms meanPenalty
end
end N18.Coupled

