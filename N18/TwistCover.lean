import N18.TwistPrice

/-! # Orienting a finite table and recovering the entire joint probability -/
namespace N18.Frames
open N18.Radial
open scoped Classical
noncomputable section

variable {p : ℝ} (D : Finset Direction) (d : Blend)

/-- Pair each ray with its opposite when making the label set. -/
abbrev Label := Pattern D × Bool

def response (i : Label D) (v : Direction) :=
  if i.2 then answer D i.1 v else !(answer D i.1 v)

def density (u : Direction) (i : Label D) :=
  max (sign i.2 * amount D d i.1 u) 0

theorem density_nonneg (u : Direction) (i : Label D) : 0 ≤ density D d u i :=
  le_max_right _ _

theorem unit (u : Direction) (hu : u ∈ D) : ∑ i, density D d u i = 1 := by
  rw [← amount_mass D d u hu, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp [density,sign]

theorem response_mean (u : Direction) (hu : u ∈ D) (v : Direction) (hv : v ∈ D) :
    ∑ i, density D d u i * sign (response D i v) = dot u v := by
  rw [← amount_moment D d u v hv,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool,density,sign,response,Bool.false_eq_true,if_true,if_false,
    one_mul,neg_mul]
  rcases le_total 0 (amount D d k u) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),zero_mul,add_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_mul,zero_add]
    cases answer D k v <;> simp

theorem response_prob (u : Direction) (hu : u ∈ D) (v : Direction) (hv : v ∈ D) (b : Bool) :
    ∑ i, density D d u i * (if response D i v = b then 1 else 0) =
      (1 + sign b * dot u v) / 2 := by
  have prob := unit D d u hu
  have mean := response_mean D d u hu v hv
  have aux (c : Bool) : (if c = b then (1:ℝ) else 0) =
      (1 + sign b * sign c)/2 := by cases b <;> cases c <;> norm_num [sign]
  simp_rw [aux, ← mul_div_assoc, mul_add, mul_one,
    show ∀ i, density D d u i * (sign b * sign (response D i v)) =
      sign b * (density D d u i * sign (response D i v)) from fun i => mul_left_comm _ _ _]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,prob,mean]

variable (hp : 1/2 < p) (hq : p < 1)

def bornMass (u : Direction) (i : Label D × Bool) :=
  prior p u i.2 * density D d (steer hp hq u i.2) i.1

theorem bornMass_nonneg (u : Direction) (i : Label D × Bool) :
    0 ≤ bornMass D d hp hq u i :=
  mul_nonneg (div_nonneg (den_pos hp hq _ _).le (by norm_num)) (density_nonneg D d _ _)

theorem bornMass_unit (u : Direction) (hu : ∀ a, steer hp hq u a ∈ D) :
    ∑ i, bornMass D d hp hq u i = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  unfold bornMass
  dsimp only
  simp_rw [← Finset.mul_sum,fun a => unit D d _ (hu a),mul_one]
  rw [Fintype.sum_bool,prior_add]

theorem bornMass_law (u : Direction) (hu : ∀ a, steer hp hq u a ∈ D)
    (v : Direction) (hv : v ∈ D) (a b : Bool) :
    ∑ i, bornMass D d hp hq u i * (if (i.2,response D i.1 v) = (a,b) then 1 else 0) =
      born p u v a b := by
  rw [Fintype.sum_prod_type,Finset.sum_comm,born_eq hp hq]
  rw [← response_prob D d _ (hu a) _ hv b]
  rw [Finset.sum_eq_single a]
  · simp [bornMass,Finset.mul_sum]
  · intro c _ h
    simp [h]
  · simp


def cover (i : Label D) := (93/50) * p * chance D d i.1

theorem cover_pos (hp : 1/2 < p) (i : Label D) :
    0 ≤ cover (p := p) D d i :=
  mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (chance_nonneg D d _)

theorem cover_sum : ∑ i, cover (p := p) D d i = (93/25)*p := by
  rw [Fintype.sum_prod_type]
  simp only [cover,Fintype.sum_bool,Finset.sum_add_distrib,← Finset.mul_sum,chance_sum]
  ring

theorem cover_bound (hd : d.hi ≤ 4/15) (hc : bias p ≤ 1/10)
    (u : Direction) (i : Label D) :
    payload (bornMass D d hp hq u) i ≤ cover (p := p) D d i := by
  rw [cover,mul_comm _ p]
  exact amount_price D d hp hq u hd hc i.1 i.2

#print axioms bornMass_law
#print axioms cover_bound
end
end N18.Frames
