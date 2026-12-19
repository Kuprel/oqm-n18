import N18.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic comparison on a finite support

We use this to turn subset inequalities for an arbitrary pair of offers
into an expectation bound for every score.
-/
namespace N18
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

private theorem finite_lower_comparison_aux
    (μ : I → ℝ) (ν : J → ℝ) (hμ : ∑ i, μ i = 1) (hν : ∑ j, ν j = 1)
    (s : Finset ℝ) (f : I → ℝ) (g : J → ℝ) (hf : ∀ i, f i ∈ s) (hg : ∀ j, g j ∈ s)
    (h : ∀ t : ℝ, (∑ j, if g j < t then ν j else 0) ≤
                  (∑ i, if f i < t then μ i else 0)) :
    ∑ i, μ i * f i ≤ ∑ j, ν j * g j := by
  classical
  induction s using Finset.strongInductionOn generalizing f g
  · rename_i s ih
    have hn : s.Nonempty := by
      by_contra e
      have q (i : I) : μ i = 0 := (e ⟨f i,hf i⟩).elim
      simp [q] at hμ
    let x := s.max' hn
    have hx : x ∈ s := Finset.max'_mem s hn
    have hmax {v} (h : v ∈ s) : v ≤ x := Finset.le_max' _ _ h
    by_cases he : (s.erase x).Nonempty
    · let y := (s.erase x).max' he
      have hy : y ∈ s.erase x := Finset.max'_mem _ he
      have hxy : y < x := lt_of_le_of_ne (hmax (Finset.mem_of_mem_erase hy))
        (Finset.mem_erase.mp hy).1
      have low {v} (h : v ∈ s) (l : v < x) : v ≤ y :=
        Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨l.ne,h⟩)
      have mem {v} (h : v ∈ s) : min v y ∈ s.erase x := by
        rcases lt_or_eq_of_le (hmax h) with h'|rfl
        · rw [min_eq_left (low h h')]
          exact Finset.mem_erase.mpr ⟨h'.ne,h⟩
        · simpa [min_eq_right hxy.le] using hy
      have ord (t : ℝ) :
          (∑ j, if min (g j) y < t then ν j else 0) ≤
          ∑ i, if min (f i) y < t then μ i else 0 := by
        by_cases hyt : y < t
        · simp [hyt,hν,hμ]
        · simpa [min_lt_iff,hyt] using h t
      have hi := ih _ (Finset.erase_ssubset hx) (fun i => min (f i) y)
        (fun j => min (g j) y) (fun i => mem (hf i)) (fun j => mem (hg j)) ord
      have es {K : Type} [Fintype K] (p v : K → ℝ) (hp : ∑ k, p k = 1)
          (hv : ∀ k, v k ∈ s) :
          ∑ k, p k * v k = (∑ k, p k * min (v k) y) +
            (x-y) * (1 - ∑ k, if v k < x then p k else 0) := by
        rw [← hp,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rcases lt_or_eq_of_le (hmax (hv k)) with h'|h'
        · rw [if_pos h',min_eq_left (low (hv k) h')]
          ring
        · rw [h', if_neg (lt_irrefl _),min_eq_right hxy.le]
          ring
      rw [es μ f hμ hf, es ν g hν hg]
      exact add_le_add hi (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (h x) _) (sub_nonneg.mpr hxy.le))
    · have eq {v} (h : v ∈ s) : v = x := by
        by_contra h'
        exact he ⟨v, Finset.mem_erase.mpr ⟨h',h⟩⟩
      simp_rw [fun i => eq (hf i), fun j => eq (hg j)]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hμ, hν]

theorem finite_lower_comparison
    (μ : I → ℝ) (ν : J → ℝ) (hμ : ∑ i, μ i = 1) (hν : ∑ j, ν j = 1)
    (f : I → ℝ) (g : J → ℝ)
    (h : ∀ t : ℝ, (∑ j, if g j < t then ν j else 0) ≤
                  (∑ i, if f i < t then μ i else 0)) :
    ∑ i, μ i * f i ≤ ∑ j, ν j * g j := by
  classical
  refine finite_lower_comparison_aux μ ν hμ hν
    (Finset.univ.image f ∪ Finset.univ.image g) f g ?_ ?_ h
  · exact fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · exact fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

#print axioms finite_lower_comparison
end
end N18
