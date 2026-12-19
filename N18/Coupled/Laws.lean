import N18.Extension.Laws
import N18.Coupled.Cut

/-!
# Continuous piecewise linear densities for a coupled pair

The first offer has density Q on the north copy. The second marginal has
densities N and S on the two copies. The signed perturbation F ⊗ H acts only
on pairs from different copies. All formulas are homogeneous in the radial
length L and the absolute vertical coordinate Z.
-/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

def kink (t L Z : ℝ) := max (Z-t*L) 0
def Q (L Z : ℝ) := 4.51505248*Z - 4.22*kink 0.228 L Z
def N (c L Z : ℝ) := 4.31*(0.228*L-Z+kink 0.228 L Z)+(c-0.2)*Z
def S (c L Z : ℝ) := L-0.009620416*(2*L-Z-2*kink 0.5 L Z)-c*Z
def F (L Z : ℝ) := 1.249*(0.80045792990224*Q L Z -
    26.466054024*kink 0.287 L Z + 26.171001544*kink 0.327 L Z)
def H (L Z : ℝ) := 0.72*L-4.35*Z+6.325*kink 0.2 L Z-2.875*kink 0.4 L Z-
    1.065*kink 0.6 L Z+1.685*kink 0.8 L Z

def lift (f : ℝ → ℝ → ℝ) (x : Radial.E) := f (lengthMass x) |charge pole x|

structure Mean (f : ℝ → ℝ → ℝ) (m : ℝ) : Prop where
  int : Integrable (lift f)
  totalEq : (∫ x, lift f x) = 2 * total pole * m

namespace Mean

variable {f g : ℝ → ℝ → ℝ} {m n : ℝ}

theorem add (hf : Mean f m) (hg : Mean g n) :
    Mean (fun L Z => f L Z + g L Z) (m+n) := by
  refine ⟨hf.int.add hg.int,?_⟩
  change (∫ x, lift f x + lift g x) = _
  rw [integral_add hf.int hg.int,hf.totalEq,hg.totalEq,mul_add]

theorem sub (hf : Mean f m) (hg : Mean g n) :
    Mean (fun L Z => f L Z - g L Z) (m-n) := by
  refine ⟨hf.int.sub hg.int,?_⟩
  change (∫ x, lift f x - lift g x) = _
  rw [integral_sub hf.int hg.int,hf.totalEq,hg.totalEq,mul_sub]

theorem mul (c : ℝ) (hf : Mean f m) :
    Mean (fun L Z => c * f L Z) (c*m) := by
  refine ⟨hf.int.const_mul c,?_⟩
  change (∫ x, c * lift f x) = _
  rw [integral_const_mul,hf.totalEq]
  ring

theorem l : Mean (fun L _ => L) 1 :=
  ⟨lengthMass_int,by rw [mul_one]; exact meanLength⟩

theorem z : Mean (fun _ Z => Z) (1/2) :=
  ⟨(int_charge pole).abs,by change total pole = _; ring⟩

theorem ramp (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Mean (kink t) ((1-t)^2/2) := by
  have eq : lift (kink t) = twins pole t :=
    funext (fun x => (Extension.pole_twins ht x).symm)
  constructor
  · rw [eq]
    exact twins_int _ _
  · rw [eq, twins_closed ht ht']
    ring

theorem changeValue (hf : Mean f m) (hn : m = n) : Mean f n := hn ▸ hf

end Mean

theorem meanQ : Mean Q 1 := by
  apply ((Mean.z.mul 4.51505248).sub
    ((Mean.ramp 0.228 (by norm_num) (by norm_num)).mul 4.22)).changeValue
  norm_num

theorem meanN (c : ℝ) : Mean (N c) (0.11202552+(c-0.2)/2) := by
  apply (((((Mean.l.mul 0.228).sub Mean.z).add
    (Mean.ramp 0.228 (by norm_num) (by norm_num))).mul 4.31).add
    (Mean.z.mul (c-0.2))).changeValue
  ring

theorem meanS (c : ℝ) : Mean (S c) (1-(0.11202552+(c-0.2)/2)) := by
  apply ((Mean.l.sub ((((Mean.l.mul 2).sub Mean.z).sub
    ((Mean.ramp 0.5 (by norm_num) (by norm_num)).mul 2)).mul 0.009620416)).sub
    (Mean.z.mul c)).changeValue
  ring

theorem meanF : Mean F 0 := by
  apply ((((meanQ.mul 0.80045792990224).sub
    ((Mean.ramp 0.287 (by norm_num) (by norm_num)).mul 26.466054024)).add
    ((Mean.ramp 0.327 (by norm_num) (by norm_num)).mul 26.171001544)).mul 1.249).changeValue
  norm_num

theorem meanH : Mean H 0 := by
  apply ((((((Mean.l.mul 0.72).sub (Mean.z.mul 4.35)).add
    ((Mean.ramp 0.2 (by norm_num) (by norm_num)).mul 6.325)).sub
    ((Mean.ramp 0.4 (by norm_num) (by norm_num)).mul 2.875)).sub
    ((Mean.ramp 0.6 (by norm_num) (by norm_num)).mul 1.065)).add
    ((Mean.ramp 0.8 (by norm_num) (by norm_num)).mul 1.685)).changeValue
  norm_num

#print axioms meanQ
#print axioms meanF
#print axioms meanH
end
end N18.Coupled
