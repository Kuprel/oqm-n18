import N18.Steering
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite samples of the sign kernel

For each fixed finite list of directions we use finitely many linear
functionals. The total absolute value on every listed unit vector is one.
Using the sign of one functional as a response recovers a scalar product.
-/
namespace N18
noncomputable section

def first : Direction := ⟨1,0,0,by norm_num⟩
def second : Direction := ⟨0,1,0,by norm_num⟩
def pole : Direction := ⟨0,0,1,by norm_num⟩

structure Probes (d : Finset Direction) where
  K : Type
  [inst : Fintype K]
  L : K → Direction → ℝ
  reply : K → Direction → Bool
  linear : ∀ k u, L k u = u.x * L k first + u.y * L k second + u.z * L k pole
  norm : ∀ u ∈ d, ∑ k, |L k u| = 1
  moment : ∀ u ∈ d, ∀ v ∈ d, ∑ k, L k u * sign (reply k v) = dot u v

attribute [instance] Probes.inst

namespace Probes
variable {p : ℝ} {d : Finset Direction} (P : Probes d)

/-- Pair each ray with its opposite when making the label set. -/
abbrev Label := P.K × Bool

def response (i : P.Label) (v : Direction) :=
  if i.2 then P.reply i.1 v else !(P.reply i.1 v)

def density (u : Direction) (i : P.Label) :=
  max (sign i.2 * P.L i.1 u) 0

theorem density_nonneg (u : Direction) (i : P.Label) : 0 ≤ P.density u i :=
  le_max_right _ _

theorem unit (u : Direction) (hu : u ∈ d) : ∑ i, P.density u i = 1 := by
  rw [← P.norm u hu, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [density,sign]

theorem response_mean (u : Direction) (hu : u ∈ d) (v : Direction) (hv : v ∈ d) :
    ∑ i, P.density u i * sign (P.response i v) = dot u v := by
  rw [← P.moment u hu v hv,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool,density,sign,response,Bool.false_eq_true,if_true,if_false,
    one_mul,neg_mul]
  rcases le_total 0 (P.L k u) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_mul,zero_add]
    cases P.reply k v <;> simp

theorem response_prob (u : Direction) (hu : u ∈ d) (v : Direction) (hv : v ∈ d) (b : Bool) :
    ∑ i, P.density u i * (if P.response i v = b then 1 else 0) =
      (1 + sign b * dot u v) / 2 := by
  have prob := P.unit u hu
  have mean := P.response_mean u hu v hv
  have aux (c : Bool) : (if c = b then (1:ℝ) else 0) =
      (1 + sign b * sign c)/2 := by cases b <;> cases c <;> norm_num [sign]
  simp_rw [aux, ← mul_div_assoc, mul_add, mul_one,
    show ∀ i, P.density u i * (sign b * sign (P.response i v)) =
      sign b * (P.density u i * sign (P.response i v)) from fun i => mul_left_comm _ _ _]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,prob,mean]

variable (hp : 1/2 < p) (hq : p < 1)

def bornMass (u : Direction) (i : P.Label × Bool) :=
  prior p u i.2 * P.density (steer hp hq u i.2) i.1

theorem bornMass_nonneg (u : Direction) (i : P.Label × Bool) :
    0 ≤ P.bornMass hp hq u i :=
  mul_nonneg (div_nonneg (den_pos hp hq _ _).le (by norm_num)) (P.density_nonneg _ _)

theorem bornMass_unit (u : Direction) (hu : ∀ a, steer hp hq u a ∈ d) :
    ∑ i, P.bornMass hp hq u i = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  unfold bornMass
  dsimp only
  simp_rw [← Finset.mul_sum,fun a => P.unit _ (hu a),mul_one]
  rw [Fintype.sum_bool,prior_add]

theorem bornMass_law (u : Direction) (hu : ∀ a, steer hp hq u a ∈ d)
    (v : Direction) (hv : v ∈ d) (a b : Bool) :
    ∑ i, P.bornMass hp hq u i * (if (i.2,P.response i.1 v) = (a,b) then 1 else 0) =
      born p u v a b := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,born_eq hp hq]
  rw [← P.response_prob _ (hu a) _ hv b]
  rw [Finset.sum_eq_single a]
  · simp [bornMass,Finset.mul_sum]
  · intro c _ h
    simp [h]
  · simp

def axial (p : ℝ) (u : Direction) (k : P.K) :=
  scale p * (u.x * P.L k first - u.y * P.L k second) + u.z * P.L k pole

theorem amplitude (u : Direction) (i : P.Label) (a : Bool) :
    P.bornMass hp hq u (i,a) =
      max ((sign i.2 * bias p * P.L i.1 pole + sign a * sign i.2 * P.axial p u i.1)/2) 0 := by
  have he := (den_pos hp hq u a).ne'
  have hn : 0 ≤ prior p u a := div_nonneg (den_pos hp hq _ _).le (by norm_num)
  change prior p u a * max (sign i.2 * P.L i.1 (steer hp hq u a)) 0 = _
  rw [mul_max_of_nonneg _ _ hn,mul_zero,P.linear i.1 (steer hp hq u a)]
  congr 1
  simp only [prior,steer,axial]
  field_simp
  ring

theorem density_split (u : Direction) (i : P.Label) :
    P.bornMass hp hq u (i,true) + P.bornMass hp hq u (i,false) =
    max (sign i.2 * bias p * P.L i.1 pole) 0 +
    max (|P.axial p u i.1| - bias p * |P.L i.1 pole|) 0 / 2 := by
  have hb : 0 ≤ bias p := by unfold bias; linarith
  rw [P.amplitude hp hq,P.amplitude hp hq]
  have aux (a b : ℝ) :
      max ((a+b)/2) 0 + max ((a-b)/2) 0 =
        max a 0 + max (|b|-|a|) 0 / 2 := by
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
      (first | rw [abs_of_nonneg ha] | rw [abs_of_nonpos ha]) <;>
      (first | rw [abs_of_nonneg hb] | rw [abs_of_nonpos hb]) <;>
      simp only [max_def] <;> split_ifs <;> linarith
  let a := sign i.2 * bias p * P.L i.1 pole
  let b := sign i.2 * P.axial p u i.1
  have ha : |a| = bias p * |P.L i.1 pole| := by
    simp only [a,abs_mul,abs_of_nonneg hb]
    cases i.2 <;> simp [sign]
  have hbb : |b| = |P.axial p u i.1| := by
    simp only [b,abs_mul]
    cases i.2 <;> simp [sign]
  rw [← ha,← hbb]
  simpa only [a,b,sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_mul,
    sub_eq_add_neg] using aux a b

#print axioms bornMass_law
#print axioms density_split
end Probes
end
end N18
