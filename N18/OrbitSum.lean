import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Convex bounds on a circular orbit

For even convex f, compare its average over a regular polygon in the
unit circle with the average over the vertices of the enclosing polygon.
The estimate holds for every starting angle.
-/
namespace N18.Quadrature
open Real
noncomputable section

def Along (f : ℝ → ℝ) : Prop :=
  ∀ x y u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    f (u*x+v*y) ≤ u*f x+v*f y

theorem Along.contract {f : ℝ → ℝ} (hc : Along f) (he : ∀ x, f (-x) = f x)
    {a : ℝ} (h : -1 ≤ a) (h' : a ≤ 1) (x : ℝ) : f (a*x) ≤ f x := by
  have hi := hc x (-x) ((1+a)/2) ((1-a)/2) (by linarith) (by linarith) (by ring)
  rw [he,show (1+a)/2*x+(1-a)/2*(-x) = a*x by ring] at hi
  linarith only [hi]

def around (n : ℕ) (d : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, f (t+i*(2*d))

theorem around_period {n : ℕ} {d : ℝ} {f : ℝ → ℝ}
    (hp : Function.Periodic f π) (hn : (n:ℝ)*(2*d) = π) :
    Function.Periodic (around n d f) (2*d) := by
  intro t
  have hi := Finset.sum_range_succ' (fun i : ℕ => f (t+i*(2*d))) n
  rw [Finset.sum_range_succ,hn,hp] at hi
  have ha (i : ℕ) : t+((i+1:ℕ):ℝ)*(2*d) = t+2*d+i*(2*d) := by
    push_cast
    ring
  simp only [ha,Nat.cast_zero,zero_mul,add_zero] at hi
  exact (add_right_cancel hi).symm

theorem reduce_angle {f : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hp : Function.Periodic f (2*d)) (t : ℝ) :
    ∃ s : ℝ, -d ≤ s ∧ s ≤ d ∧ f s = f t := by
  let n := ⌊(t+d)/(2*d)⌋
  have h := (le_div_iff₀ (by positivity : 0 < 2*d)).mp (Int.floor_le ((t+d)/(2*d)))
  have h' := (div_lt_iff₀ (by positivity : 0 < 2*d)).mp (Int.lt_floor_add_one ((t+d)/(2*d)))
  refine ⟨t - n • (2*d),?_,?_,hp.sub_zsmul_eq n⟩ <;>
    rw [zsmul_eq_mul] <;> unfold n <;> linarith only [h,h']

theorem coefficients {d s : ℝ} (h : 0 < d) (h' : d < π/2) (hl : -d ≤ s) (hr : s ≤ d) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      ∀ t : ℝ, cos (s+t) = cos s *
        (u * (cos (-d+t)/cos d) + v * (cos (d+t)/cos d)) := by
  have a : 0 < sin d := sin_pos_of_pos_of_lt_pi h (by linarith)
  have b : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith,h'⟩
  have c : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  refine ⟨sin (d-s)/(2*sin d*cos s),sin (d+s)/(2*sin d*cos s),?_,?_,?_,?_⟩
  · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by positivity)
  · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) (by positivity)
  · rw [← add_div,div_eq_iff (by positivity),sin_add,sin_sub]
    ring
  · intro t
    rw [cos_add,cos_add,cos_add,sin_sub,sin_add,cos_neg,sin_neg]
    field_simp
    ring

theorem polygon {n : ℕ} {d : ℝ} {f : ℝ → ℝ} (hc : Along f)
    (he : ∀ x, f (-x) = f x) (h : 0 < d) (h' : d < π/2)
    (hn : (n:ℝ)*(2*d) = π) (t : ℝ) :
    around n d (fun y => f (cos y)) t ≤ around n d (fun y => f (cos y / cos d)) d := by
  have hp : Function.Periodic (fun y => f (cos y)) π := fun x => by simp only [cos_add_pi,he]
  have hp' : Function.Periodic (fun y => f (cos y/cos d)) π :=
    fun x => by simp only [cos_add_pi,neg_div,he]
  obtain ⟨s,hl,hr,hs⟩ := reduce_angle h (around_period hp hn) t
  obtain ⟨u,v,hu,hv,huv,hi⟩ := coefficients h h' hl hr
  rw [← hs]
  have aux (i : ℕ) : f (cos (s+i*(2*d))) ≤
      u * f (cos (-d+i*(2*d)) / cos d) + v * f (cos (d+i*(2*d)) / cos d) := by
    rw [hi]
    exact (hc.contract he (neg_one_le_cos s) (cos_le_one s) _).trans (hc _ _ _ _ hu hv huv)
  have q := Finset.sum_le_sum (s := Finset.range n) (fun i _ => aux i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at q
  have q' := around_period hp' hn (-d)
  rw [show -d+2*d=d by ring] at q'
  unfold around at *
  rw [← q',← add_mul,huv,one_mul] at q
  exact q

#print axioms polygon
end
end N18.Quadrature
