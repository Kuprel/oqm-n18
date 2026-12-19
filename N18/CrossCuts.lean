import N18.Rejection

/-!
# Adding a second family of replies

Some seeds give two ordinary replies. The remaining seeds give one ordinary
reply and one auxiliary reply, sampled independently on this branch. A single
cut on the ordinary replies suffices. For any fixed cut the worst subset of
auxiliary replies can be found one label at a time.
-/
namespace N18
open Set
noncomputable section

variable {K L : Type} [Fintype K] [Fintype L]

def crossCost (a : ℝ) (e m : L → ℝ) : ℝ :=
  ∑ i, max (a * e i - m i) 0

theorem crossCost_iff (a r : ℝ) (e m : L → ℝ) :
    crossCost a e m ≤ r ↔ ∀ B : Set L,
      a * (∑ i, B.indicator e i) ≤ r + ∑ i, B.indicator m i := by
  have eqn (B : Set L) : a * (∑ i, B.indicator e i) - (∑ i, B.indicator m i) =
      ∑ i, B.indicator (fun j => a * e j - m j) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ B <;> simp [h]
  constructor
  · intro h B
    rw [← sub_le_iff_le_add, eqn]
    apply le_trans _ h
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ B <;> simp [hi]
  · intro h
    let B := {i | m i ≤ a * e i}
    specialize h B
    rw [← sub_le_iff_le_add, eqn] at h
    apply le_trans _ h
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : m i ≤ a * e i
    · rw [indicator_of_mem (show i ∈ B from hi), max_eq_left (sub_nonneg.mpr hi)]
    · rw [indicator_of_notMem (show i ∉ B from hi),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge hi))]

theorem crossCost_le (a C : ℝ) (e m : L → ℝ)
    (ha : 0 ≤ a) (hm : ∀ i, 0 ≤ m i) (hc : ∀ i, C * m i ≤ e i) :
    crossCost a e m ≤ a * (∑ i, e i) - min 1 (a*C) * (∑ i, m i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine max_le ?_ (sub_nonneg.mpr ?_)
  · exact sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (a*C)) (hm i)) _
  · calc
      min 1 (a*C) * m i ≤ a*C * m i := mul_le_mul_of_nonneg_right (min_le_right _ _) (hm i)
      _ = a * (C * m i) := mul_assoc _ _ _
      _ ≤ a * e i := mul_le_mul_of_nonneg_left (hc i) ha

def trapped (P : K × K → ℝ) (A : Set K) : ℝ :=
  ∑ i, {j : K × K | j.1 ∈ A ∧ j.2 ∈ A}.indicator P i

def crossCut (P : K × K → ℝ) (q f : K → ℝ) (e m : L → ℝ) : Prop :=
  ∀ A : Set K, trapped P A + crossCost (∑ k, A.indicator q k) e m ≤
    ∑ k, A.indicator f k

theorem crossCut_iff (P : K × K → ℝ) (q f : K → ℝ) (e m : L → ℝ) :
    crossCut P q f e m ↔ ∀ A : Set K, ∀ B : Set L,
      trapped P A + (∑ k, A.indicator q k) * (∑ l, B.indicator e l) ≤
        (∑ k, A.indicator f k) + ∑ l, B.indicator m l := by
  unfold crossCut
  simp_rw [← le_sub_iff_add_le', crossCost_iff]
  constructor <;> intro h A B <;> linarith only [h A B]

#print axioms crossCut_iff
#print axioms crossCost_le
end
end N18
