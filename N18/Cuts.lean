import N18.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An inequality involving only Alice's choices

At any fixed Bob setting the optimal deterministic answer to each of the two
messages is the sign of the corresponding signed sum. Thus one can omit Bob
completely when constructing a distribution on Alice's output and message.
-/
namespace N18
noncomputable section
open Set
namespace Cuts

abbrev Choice := Direction → Bool × Bool

def hit (f : Choice) (u : Direction) (a : Bool) : ℝ :=
  if (f u).1 = a then 1 else 0

def cut (f : Choice) (u : Direction) (a m : Bool) : ℝ :=
  if f u = (a,m) then 1 else 0

def marginal (p : ℝ) (u : Direction) (a : Bool) : ℝ :=
  (1 + sign a * (2*p-1) * u.z)/2

def moment (p : ℝ) (u v : Direction) (a : Bool) : ℝ :=
  ((2*p-1)*v.z + sign a * correlation p u v)/2

theorem split (p : ℝ) (u v : Direction) (a b : Bool) :
    born p u v a b = marginal p u a / 2 + sign b / 2 * moment p u v a := by
  unfold born marginal moment
  ring

theorem split_vertex (ω : Plan) (u v : Direction) (a b : Bool) :
    (if lookup.outcome u v ω = (a,b) then (1 : ℝ) else 0) =
      hit ω.1 u a / 2 + sign b / 2 * ∑ m, cut ω.1 u a m * sign (ω.2 (m,v)) := by
  simp only [hit,cut,Strategy.outcome,lookup,Fintype.sum_bool,Prod.mk.injEq]
  obtain ⟨x,y⟩ := ω
  cases e : x u with
  | mk q r =>
    cases r <;> cases b <;> by_cases h : q = a <;>
      cases et : y (true,v) <;> cases ef : y (false,v) <;> norm_num [sign,h,e,et,ef]

variable {ι : Type} [Fintype ι]
def tally (f : Choice) (u : ι → Direction) (a : ι → Bool) (r : ι → ℝ) (m : Bool) : ℝ :=
  ∑ i, r i * cut f (u i) (a i) m

/-- A finite probability model on Alice's side of the experiment. -/
structure Distribution (p : ℝ) (u : ι → Direction) (a : ι → Bool) where
  I : Type
  [finite : Fintype I]
  prob : I → ℝ
  pos : ∀ j, 0 ≤ prob j
  norm : ∑ j, prob j = 1
  alice : I → Choice
  left : ∀ i, ∑ j, prob j * hit (alice j) (u i) (a i) = marginal p (u i) (a i)
  bound : ∀ (r : ι → ℝ) (v : Direction), ∑ i, r i * moment p (u i) v (a i) ≤
    ∑ j, prob j * ∑ m, |tally (alice j) u a r m|

attribute [instance] Distribution.finite

def vote (r : ℝ) : Bool := if 0 ≤ r then true else false

theorem vote_eq (r : ℝ) : r * sign (vote r) = |r| := by
  by_cases h : 0 ≤ r
  · simp [vote,sign,h,abs_of_nonneg h]
  · simp [vote,sign,h,abs_of_neg (not_le.mp h)]

variable {p : ℝ} {u : ι → Direction} {a : ι → Bool}
  (P : Distribution p u a)

theorem responds (r : ι → ℝ) (v : Direction) :
    ∑ i, r i * moment p (u i) v (a i) ≤
      ∑ j, P.prob j * ∑ i, r i * ∑ m, cut (P.alice j) (u i) (a i) m *
        sign (vote (tally (P.alice j) u a r m)) := by
  apply le_trans (P.bound r v)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_congr rfl
  intro m _
  rw [← vote_eq]
  unfold tally
  rw [Finset.sum_mul]
  simp [mul_assoc]

theorem suffices_for_oneBit
    (h : ∀ (ι : Type) [Fintype ι] (u : ι → Direction) (a : ι → Bool),
      Nonempty (Distribution p u a)) : OneBit p := by
  apply of_bellBound
  classical
  intro ι inst t w L hL
  let u i := (t i).u
  let a i := (t i).a
  let v i := (t i).v
  let b i := (t i).b
  obtain ⟨P⟩ := h ι u a
  let ys := Finset.univ.image v
  have hy (i : ι) : v i ∈ ys := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let r (y : Direction) (i : ι) := if v i = y then w i * (sign (b i) / 2) else 0
  let ω (j : P.I) : Plan := (P.alice j,fun z => vote (tally (P.alice j) u a (r z.2) z.1))
  let out (j : P.I) (y : Direction) (i : ι) :=
    ∑ m, cut (P.alice j) (u i) (a i) m * sign ((ω j).2 (m,y))
  have upper : ∑ i, w i * (sign (b i) / 2) * moment p (u i) (v i) (a i) ≤
      ∑ j, P.prob j * ∑ i, w i * (sign (b i) / 2) * out j (v i) i := by
    have aux : ∑ y ∈ ys, ∑ i, r y i * moment p (u i) y (a i) ≤
        ∑ y ∈ ys, ∑ j, P.prob j * ∑ i, r y i * out j y i :=
      Finset.sum_le_sum (fun y _ => responds P (r y) y)
    rw [Finset.sum_comm, Finset.sum_comm (s := ys) (t := Finset.univ (α := P.I))] at aux
    have e (j : P.I) : ∑ y ∈ ys, P.prob j * ∑ i, r y i * out j y i =
        P.prob j * ∑ i, w i * (sign (b i) / 2) * out j (v i) i := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [r,ite_mul,hy]
    simp_rw [e] at aux
    simpa only [r,ite_mul,zero_mul,Finset.sum_ite_eq,hy,if_true] using aux
  have lh : ∑ i, w i * (marginal p (u i) (a i) / 2) =
      ∑ j, P.prob j * ∑ i, w i * (hit (P.alice j) (u i) (a i) / 2) := by
    simp_rw [← P.left, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_div_assoc',mul_left_comm]
  have eh : ∑ i, w i * (t i).target p =
      (∑ i, w i * (marginal p (u i) (a i) / 2)) +
      ∑ i, w i * (sign (b i) / 2) * moment p (u i) (v i) (a i) := by
    simp [Trial.target,split,mul_add,Finset.sum_add_distrib,mul_assoc,u,a,v,b]
  rw [eh,lh]
  refine le_trans (add_le_add le_rfl upper) ?_
  rw [← Finset.sum_add_distrib]
  refine le_trans (b := ∑ j, P.prob j * L) ?_ (by rw [← Finset.sum_mul,P.norm,one_mul])
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (P.pos j)
  refine le_trans (b := ∑ i, w i * vertex t (ω j) i) ?_ (hL _)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  have ev : vertex t (ω j) i = hit (P.alice j) (u i) (a i) / 2 +
      sign (b i) / 2 * out j (v i) i := by
    rw [← show hit (ω j).1 (u i) (a i) / 2 + sign (b i) / 2 *
      ∑ m, cut (ω j).1 (u i) (a i) m * sign ((ω j).2 (m,v i)) =
      hit (P.alice j) (u i) (a i) / 2 + sign (b i) / 2 * out j (v i) i from rfl]
    rw [← split_vertex]
    by_cases hk : lookup.outcome (t i).u (t i).v (ω j) = ((t i).a,(t i).b) <;>
      simp [vertex,Trial.event,Set.indicator,u,v,a,b,hk]
  rw [ev,mul_add,mul_assoc]

#print axioms suffices_for_oneBit
end Cuts
end
end N18
