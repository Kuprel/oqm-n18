import N18.Order
import N18.Menus

/-!
# Sampling from two offers

A shared seed offers a pair of labels, one per bit. For a fixed input Alice
wants to choose a label with a prescribed law, possibly correlating it with
her output. A subset need only have enough target mass to accommodate those
seeds whose two labels are both in the subset. We use this test directly on
a separating inequality, so no choice of transport maps on a continuum is
required.
-/
namespace N18
noncomputable section
open Set

structure Offers (p : ℝ) (xs ys : Finset Direction) where
  K : Type
  [labels : Fintype K]
  I : Type
  [seeds : Fintype I]
  prob : I → ℝ
  nonneg : ∀ j, 0 ≤ prob j
  norm : ∑ j, prob j = 1
  offer : I → Bool → K
  reply : K → Direction → Bool
  mass : Direction → K × Bool → ℝ
  pos : ∀ u ∈ xs, ∀ i, 0 ≤ mass u i
  one : ∀ u ∈ xs, ∑ i, mass u i = 1
  forced : ∀ u ∈ xs, ∀ A : Set K,
    ∑ j, {j | ∀ m, offer j m ∈ A}.indicator prob j ≤
    ∑ i, {i : K × Bool | i.1 ∈ A}.indicator (mass u) i
  law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
    ∑ i, mass u i * (if (i.2, reply i.1 v) = (a,b) then 1 else 0) = born p u v a b

attribute [instance] Offers.labels Offers.seeds

namespace Offers
variable {p : ℝ} {xs ys : Finset Direction} (P : Offers p xs ys)

def label (j : P.I) (m : Move) : P.K × Bool := (P.offer j m.2,m.1)

theorem compare (u : Direction) (hu : u ∈ xs) (f : P.K × Bool → ℝ)
    (g : P.I → ℝ) (bound : ∀ j m, f (P.label j m) ≤ g j) :
    ∑ i, P.mass u i * f i ≤ ∑ j, P.prob j * g j := by
  classical
  apply finite_lower_comparison _ _ (P.one u hu) P.norm
  intro t
  let A := {k : P.K | ∀ a : Bool, f (k,a) < t}
  refine le_trans ?_ (le_trans (P.forced u hu A) ?_)
  · apply Finset.sum_le_sum
    intro j _
    by_cases h : g j < t
    · have hj : j ∈ {j | ∀ m, P.offer j m ∈ A} :=
        fun m a => lt_of_le_of_lt (bound j (a,m)) h
      rw [Set.indicator_of_mem hj, if_pos h]
    · rw [if_neg h]
      exact Set.indicator_nonneg (fun k _ => P.nonneg k) _
  · apply Finset.sum_le_sum
    intro i _
    by_cases h : i.1 ∈ A
    · rw [Set.indicator_of_mem (show i ∈ {i : P.K × Bool | i.1 ∈ A} from h),
        if_pos (show f i < t from h i.2)]
    · rw [Set.indicator_of_notMem (show i ∉ {i : P.K × Bool | i.1 ∈ A} from h)]
      split
      · exact P.pos u hu i
      · exact le_rfl
end Offers

theorem of_offers {p : ℝ} (h : ∀ xs ys, Nonempty (Offers p xs ys)) : OneBit p := by
  apply of_bellBound
  classical
  intro ι inst t w L hl
  let xs := Finset.univ.image (fun i => (t i).u)
  let ys := Finset.univ.image (fun i => (t i).v)
  have hu (i : ι) : (t i).u ∈ xs := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hv (i : ι) : (t i).v ∈ ys := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨P⟩ := h xs ys
  let gain (i : ι) (k : P.K × Bool) :=
    w i * if (k.2,P.reply k.1 (t i).v) = ((t i).a,(t i).b) then (1 : ℝ) else 0
  let row (u : Direction) (k : P.K × Bool) :=
    ∑ i : ι, if (t i).u = u then gain i k else 0
  have hopt (j : P.I) (u : Direction) : ∃ m, ∀ r,
      row u (P.label j r) ≤ row u (P.label j m) := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun m => row u (P.label j m)) Finset.univ_nonempty
    exact ⟨k, fun m => hk m (Finset.mem_univ _)⟩
  choose opt hopt using hopt
  have hscore (j : P.I) : ∑ u ∈ xs, row u (P.label j (opt j u)) ≤ L := by
    let ω : Plan := (opt j, fun z => P.reply (P.offer j z.1) z.2)
    have e (i : ι) : gain i (P.label j (opt j (t i).u)) = w i * vertex t ω i := by
      by_cases he : ω ∈ (t i).event
      · rw [vertex, Set.indicator_of_mem he]
        change ((opt j (t i).u).1,P.reply (P.offer j (opt j (t i).u).2) (t i).v) =
          ((t i).a,(t i).b) at he
        unfold gain Offers.label
        exact congrArg (w i * ·) (if_pos he)
      · rw [vertex, Set.indicator_of_notMem he]
        change ¬ ((opt j (t i).u).1,P.reply (P.offer j (opt j (t i).u).2) (t i).v) =
          ((t i).a,(t i).b) at he
        unfold gain Offers.label
        exact congrArg (w i * ·) (if_neg he)
    unfold row
    rw [Finset.sum_comm]
    simpa [hu,e] using hl ω
  have heq : ∑ i, w i * (t i).target p =
      ∑ u ∈ xs, ∑ k, P.mass u k * row u k := by
    unfold row
    simp_rw [Finset.mul_sum]
    conv_rhs =>
      enter [2,u]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := xs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Trial.target
    rw [← P.law _ (hu i) _ (hv i) _ _]
    simp [Finset.mul_sum,gain,hu,mul_comm,mul_ite,ite_mul]
  rw [heq]
  refine le_trans (Finset.sum_le_sum fun u h =>
    P.compare u h (row u) (fun j => row u (P.label j (opt j u))) (fun j => hopt j u)) ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hscore j) (P.nonneg j)) ?_
  rw [← Finset.sum_mul, P.norm, one_mul]

#print axioms of_offers
end
end N18
