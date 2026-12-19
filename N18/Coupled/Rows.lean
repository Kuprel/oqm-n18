import N18.Coupled.Integer
import N18.Coupled.Edge

/-! # Checking the total cost at a polygon vertex -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate Finset
noncomputable section

def Rule.grid (r : Rule) : Grid := certified D r.angles.y r.angles.n r.angles.pos r.angles.bound

def Rule.amount (r : Rule) (H : ℕ) (V : Count) (X B : ℕ) := r.total H V.pos V.neg X B

def Rule.layers (r : Rule) (c S a : ℕ) (v : Count) (b : ℕ) (g : Count) (t z : XY) : ℕ :=
  let X := Count.height t.1 z.1
  let B := S*t.2*z.2*10^18
  let h := Count.height c z.1
  r.amount h (Count.south c a v z.1) X B +
    r.amount h (Count.north c a b g z.1) X B + 2*r.angles.n*Count.extra z.1*10^36

def Rule.value (r : Rule) (c S a : ℕ) (v : Count) (b : ℕ) (g : Count)
    (x : XY) (s : List XY) (t : XY) : ℕ :=
  trap (r.layers c S a v b g t) x s

def reserve (a : ℕ) (v : Count) (b : ℕ) (g : Count) (m : ℕ) : Count :=
  ((Count.mul ⟨D,a⟩ ⟨D,b⟩).add (v.mul g)).add ⟨40923780000000,m*m⟩

def Rule.entry (r : Rule) (c S a : ℕ) (v : Count) (b : ℕ) (g : Count)
    (m : ℕ) (x : XY) (s : List XY) (t : XY) : Bool :=
  let R := reserve a v b g m
  decide (r.value c S a v b g x s t + 4*r.angles.n*R.neg*10^36 ≤
    4*r.angles.n*R.pos*10^36)

def Rule.test (r : Rule) (z t : Polygon) (c S a : ℕ) (v : Count) (b : ℕ) (g : Count) (m : ℕ) : Bool :=
  (t.x :: t.xs).all (r.entry c S a v b g m z.x z.xs)

variable (r : Rule) (c S a : ℕ) (v : Count) (b : ℕ) (g : Count) (m : ℕ)

theorem reserve_eq :
    (reserve a v b g m).val =
      10^12*((1-read D a)*(1-read D b)+v.unit*g.unit-read D m^2+40.92378) := by
  simp only [reserve,Count.plus,Count.prod,Count.val_eq v,Count.val_eq g]
  norm_num [Count.val,Exact.read,D]
  ring

theorem Rule.amount_eq (V : Count) (t z : XY) :
    (r.amount (Count.height c z.1) V (Count.height t.1 z.1) (S*t.2*z.2*10^18):ℝ) =
    ∑ i ∈ range r.angles.n, pairPart (10^42*(read D c*read D z.1)) V.val
      (10^42*(read D t.1*read D z.1)) (10^42*(read D S*read D t.2*read D (r.angles.y i)*read D z.2)) := by
  rw [amount,total_eq,Count.height_eq,Count.height_eq]
  refine sum_congr rfl fun i _ => ?_
  have h : ((S*t.2*z.2*10^18:ℕ):ℝ)*r.angles.y i =
      10^42*(read D S*read D t.2*read D (r.angles.y i)*read D z.2) := by
    norm_num [Exact.read,D]
    ring
  rw [h,Count.val]

theorem Rule.layers_eq (t z : XY) :
    (r.layers c S a v b g t z:ℝ) =
      10^42 * row r.grid (Count.bill c a v b g) (read D S)
        (read D t.1) (read D t.2) (read D z.1) (read D z.2) := by
  have h : ((2*r.angles.n*Count.extra z.1*10^36:ℕ):ℝ) =
      ∑ _ ∈ range r.angles.n, (10:ℝ)^42 * (2*penalty 1 (read D z.1)) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Count.extra_eq]
    ring
  simp only [layers,Nat.cast_add,h,amount_eq,Count.north_eq c a v b g,
    Count.south_eq c a v b g,pair_scale (show (0:ℝ) ≤ 10^42 by positivity)]
  rw [row,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [grid,certified,Count.bill,Bill.both,Bill.fee,pairPart,part]
  ring

variable {x : XY} {s : List XY}

theorem trap_scaled (F : XY → ℕ) (G : ℝ → ℝ → ℝ)
    (h : ∀ z, (F z:ℝ) = 10^42 * G (read D z.1) (read D z.2))
    (hx : chain (point D x) (s.map (point D))) :
    (trap F x s:ℝ) = 2 * 10^48 * area G (point D x) (s.map (point D)) := by
  induction s generalizing x with
  | nil => simp [trap,area]
  | cons y s ih =>
    have hd : (0:ℝ) < D := by norm_num [D]
    have hz : x.1 ≤ y.1 := by
      have hc : (↑x.1:ℝ)/D < ↑y.1/D := hx.1.1
      exact_mod_cast ((div_lt_div_iff_of_pos_right hd).mp hc).le
    rw [trap,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hz,Nat.cast_add,h,h,ih hx.2,
        List.map_cons,area,← read_mul (show 0 < D by decide) y.1,← read_mul (show 0 < D by decide) x.1]
    norm_num [point,D]
    ring

theorem Rule.value_eq (hx : chain (point D x) (s.map (point D))) (t : XY) :
    (r.value c S a v b g x s t:ℝ) = 2*10^48*estimate r.grid (point D x) (s.map (point D))
       (Count.bill c a v b g) (read D S) (read D t.1) (read D t.2) :=
  trap_scaled _ _ (r.layers_eq c S a v b g t) hx

theorem Rule.entry_sound (hx : chain (point D x) (s.map (point D))) {t : XY}
    (h : r.entry c S a v b g m x s t = true) :
    estimate r.grid (point D x) (s.map (point D)) (Count.bill c a v b g)
        (read D S) (read D t.1) (read D t.2) ≤
      2*r.angles.n*((1-read D a)*(1-read D b)+v.unit*g.unit-read D m^2+40.92378) := by
  let R := reserve a v b g m
  have he : r.value c S a v b g x s t + 4*r.angles.n*R.neg*10^36 ≤
      4*r.angles.n*R.pos*10^36 := of_decide_eq_true h
  have h' : (r.value c S a v b g x s t:ℝ) + 4*(r.angles.n:ℝ)*R.neg*10^36 ≤
      4*(r.angles.n:ℝ)*R.pos*10^36 := by exact_mod_cast he
  rw [r.value_eq c S a v b g hx] at h'
  have hh : (R.pos:ℝ)-R.neg = 10^12*((1-read D a)*(1-read D b)+v.unit*g.unit-read D m^2+40.92378) :=
    reserve_eq a v b g m
  linarith only [h',congrArg (fun t : ℝ => 4*(r.angles.n:ℝ)*t*10^36) hh]

#print axioms Rule.entry_sound
end
end N18.Coupled
