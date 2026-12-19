import N18.Problem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pure conditional states

The two possible outputs at a fixed setting give a pair of pure states at
Bob. The mean of the two weighted Bloch vectors is independent of that
setting. We keep the sign of the Pauli y term explicit.
-/
namespace N18
noncomputable section

def bias (p : ℝ) := 2*p-1
def scale (p : ℝ) := 2 * Real.sqrt p * Real.sqrt (1-p)
def dot (u v : Direction) := u.x*v.x + u.y*v.y + u.z*v.z

def Direction.neg (u : Direction) : Direction :=
  ⟨-u.x,-u.y,-u.z, by simpa using u.unit⟩

theorem sign_sq (a : Bool) : sign a ^ 2 = 1 := by
  cases a <;> norm_num [sign]

theorem scale_sq {p : ℝ} (hp : 1/2 < p) (hq : p < 1) :
    scale p ^ 2 = 1 - bias p ^ 2 := by
  unfold scale bias
  rw [mul_pow,mul_pow, Real.sq_sqrt (show 0 ≤ p by linarith),
    Real.sq_sqrt (sub_nonneg.mpr hq.le)]
  ring

theorem Direction.z_bounds (u : Direction) : -1 ≤ u.z ∧ u.z ≤ 1 := by
  constructor <;> nlinarith [u.unit, sq_nonneg u.x, sq_nonneg u.y]

theorem dot_self (v : Direction) : dot v v = 1 := by
  simpa [dot,pow_two] using v.unit

theorem dot_bounds (v w : Direction) : -1 ≤ dot v w ∧ dot v w ≤ 1 := by
  unfold dot
  constructor
  · nlinarith [v.unit,w.unit,sq_nonneg (v.x+w.x),sq_nonneg (v.y+w.y),sq_nonneg (v.z+w.z)]
  · nlinarith [v.unit,w.unit,sq_nonneg (v.x-w.x),sq_nonneg (v.y-w.y),sq_nonneg (v.z-w.z)]

def den (p : ℝ) (u : Direction) (a : Bool) := 1 + sign a * bias p * u.z
def prior (p : ℝ) (u : Direction) (a : Bool) := den p u a / 2

theorem den_pos {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) :
    0 < den p u a := by
  have hb : 0 ≤ bias p := by unfold bias; linarith
  have hb' : bias p < 1 := by unfold bias; linarith
  have hu := u.z_bounds
  cases a <;> simp [den,sign] <;> nlinarith

theorem prior_add (p : ℝ) (u : Direction) : prior p u true + prior p u false = 1 := by
  unfold prior den
  simp only [sign, Bool.false_eq_true, if_false, if_true]
  ring

theorem norm_identity {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) :
    (sign a * scale p * u.x)^2 + (-sign a * scale p * u.y)^2 +
      (bias p + sign a * u.z)^2 = den p u a ^ 2 := by
  rw [mul_pow, mul_pow, mul_pow (-sign a * scale p),mul_pow (-sign a),neg_sq,
    sign_sq,scale_sq hp hq]
  unfold den
  have h := congrArg ((1 - bias p ^ 2) * ·) u.unit
  cases a <;> simp [sign] <;> linarith only [h]

def steer {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) : Direction where
  x := sign a * scale p * u.x / den p u a
  y := -sign a * scale p * u.y / den p u a
  z := (bias p + sign a * u.z) / den p u a
  unit := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,norm_identity hp hq]
    exact div_self (pow_ne_zero _ (den_pos hp hq u a).ne')

theorem born_eq {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u v : Direction) (a b : Bool) :
    born p u v a b =
      prior p u a * ((1 + sign b * dot (steer hp hq u a) v) / 2) := by
  have he := (den_pos hp hq u a).ne'
  have hg : born p u v a b = (den p u a + sign b *
      (bias p * v.z + sign a * (u.z*v.z + scale p * (u.x*v.x-u.y*v.y)))) / 4 := by
    unfold born den bias correlation scale
    ring
  rw [hg]
  unfold dot prior
  simp only [steer]
  field_simp
  ring

theorem born_two {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u v : Direction) (a : Bool) :
    born p u v a false + born p u v a true = prior p u a := by
  rw [born_eq hp hq,born_eq hp hq]
  simp only [sign,Bool.false_eq_true,if_false,if_true]
  ring

theorem born_support {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) :
    born p u (steer hp hq u a) a false = 0 ∧
    born p u (steer hp hq u a) a true = prior p u a := by
  simp [born_eq hp hq,dot_self,sign]

theorem born_nonneg {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (u v : Direction) (a b : Bool) :
    0 ≤ born p u v a b := by
  rw [born_eq hp hq]
  refine mul_nonneg (div_nonneg (den_pos hp hq _ _).le (by norm_num)) (div_nonneg ?_ (by norm_num))
  have hb := dot_bounds (steer hp hq u a) v
  cases b <;> simp [sign] <;> linarith

#print axioms born_eq
#print axioms born_support
end
end N18
