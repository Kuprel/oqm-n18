import N18.Dual

/-!
# Two response tables per draw

For a finite menu of Bob's tests a deterministic reply is a Boolean table.
The distribution on pairs of such tables must be independent of Alice's
setting. Alice is free to split each pair's weight among four moves. The two
coordinates of a move are her output and her message respectively.
-/
namespace N18
noncomputable section
open MeasureTheory Set

abbrev Move := Bool × Bool
abbrev Responses := Bool → Direction → Bool

/-- A finite distribution of response pairs, with an input-dependent split. -/
structure Menu (p : ℝ) (xs ys : Finset Direction) where
  I : Type
  [finite : Fintype I]
  seed : I → ℝ
  seed_nonneg : ∀ i, 0 ≤ seed i
  prob : ∑ i, seed i = 1
  reply : I → Responses
  mass : Direction → I → Move → ℝ
  nonneg : ∀ u ∈ xs, ∀ i m, 0 ≤ mass u i m
  independent : ∀ u ∈ xs, ∀ i, ∑ m, mass u i m = seed i
  law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
    ∑ i, ∑ m, mass u i m * (if (m.1, reply i m.2 v) = (a,b) then 1 else 0) = born p u v a b

attribute [instance] Menu.finite

/-- When the only information about the other party is its pair of tables,
Alice can optimize separately for each of her settings. -/
theorem of_menus {p : ℝ} (h : ∀ xs ys, Nonempty (Menu p xs ys)) : OneBit p := by
  apply of_bellBound
  classical
  intro ι inst t w L hl
  let xs := Finset.univ.image (fun i => (t i).u)
  let ys := Finset.univ.image (fun i => (t i).v)
  have hu (i : ι) : (t i).u ∈ xs := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hv (i : ι) : (t i).v ∈ ys := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨P⟩ := h xs ys
  let gain (i : ι) (j : P.I) (m : Move) :=
    w i * if (m.1,P.reply j m.2 (t i).v) = ((t i).a,(t i).b) then (1 : ℝ) else 0
  let row (j : P.I) (u : Direction) (m : Move) :=
    ∑ i : ι, if (t i).u = u then gain i j m else 0
  have hopt (j : P.I) (u : Direction) : ∃ k, ∀ m, row j u m ≤ row j u k := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (row j u) Finset.univ_nonempty
    exact ⟨k, fun m => hk m (Finset.mem_univ _)⟩
  choose opt hopt using hopt
  have hscore (j : P.I) : ∑ u ∈ xs, row j u (opt j u) ≤ L := by
    let ω : Plan := (opt j, fun z => P.reply j z.1 z.2)
    have e (i : ι) : gain i j (opt j (t i).u) = w i * vertex t ω i := by
      by_cases he : ω ∈ (t i).event
      · rw [vertex, Set.indicator_of_mem he]
        change ((opt j (t i).u).1,P.reply j (opt j (t i).u).2 (t i).v) =
          ((t i).a,(t i).b) at he
        unfold gain
        exact congrArg (w i * ·) (if_pos he)
      · rw [vertex, Set.indicator_of_notMem he]
        change ¬ ((opt j (t i).u).1,P.reply j (opt j (t i).u).2 (t i).v) =
          ((t i).a,(t i).b) at he
        unfold gain
        exact congrArg (w i * ·) (if_neg he)
    unfold row
    rw [Finset.sum_comm]
    simpa [hu,e] using hl ω
  have hbound (j : P.I) :
      ∑ u ∈ xs, ∑ m, P.mass u j m * row j u m ≤ P.seed j * L := by
    have hj := P.seed_nonneg j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hscore j) hj)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hx => ?_
    rw [← P.independent u hx j,Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (hopt j u m) (P.nonneg u hx j m)
  have heq : ∑ i, w i * (t i).target p =
      ∑ j, ∑ u ∈ xs, ∑ m, P.mass u j m * row j u m := by
    have hj (j : P.I) : ∑ u ∈ xs, ∑ m, P.mass u j m * row j u m =
        ∑ i, ∑ m, P.mass (t i).u j m * gain i j m := by
      unfold row
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        enter [2,u]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp [mul_ite,hu]
    simp_rw [hj]
    rw [Finset.sum_comm (s := Finset.univ (α := P.I))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Trial.target
    rw [← P.law _ (hu i) _ (hv i) _ _]
    simp [Finset.mul_sum,gain,mul_comm]
  rw [heq]
  apply le_trans (Finset.sum_le_sum (fun j _ => hbound j))
  rw [← Finset.sum_mul,P.prob,one_mul]

#print axioms of_menus
end
end N18
