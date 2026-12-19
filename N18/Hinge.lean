import N18.Rejection

/-!
# A two-variable bound for the selection problem

For fixed first mass a, choose the slope b of a supporting line.
The positive parts are taken separately on each label, allowing a
subsequent integral estimate before the sign cells are assembled.
-/
namespace N18
open Set
noncomputable section

variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

def loss (q e m : K → ℝ) (a b : ℝ) :=
  ∑ k, max (m k - a * e k - b * q k) 0

theorem hinge_cut (q e m : K → ℝ) (hq : ∀ k, 0 ≤ q k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1) (nm : ∑ k, m k = 1)
    (test : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∃ b, loss q e m a b ≤ (1-a)*(1-b))
    (A : Set K) :
    (∑ k, A.indicator q k) * (∑ k, A.indicator e k) ≤ ∑ k, A.indicator m k := by
  let a := ∑ k, A.indicator q k
  have ha : 0 ≤ a :=
    Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun k _ => hq k) _)
  have ha' : a ≤ 1 := by
    rw [← nq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]
  obtain ⟨b,hb⟩ := test a ha ha'
  have he (k) :
      (m k - a * e k - b * q k) + a * A.indicator e k + b * A.indicator q k -
          A.indicator m k ≤ max (m k - a * e k - b * q k) 0 := by
    by_cases h : k ∈ A
    · simp only [Set.indicator_of_mem h]
      linarith only [le_max_right (m k - a * e k - b * q k) 0]
    · simpa only [Set.indicator_of_notMem h,mul_zero,add_zero,sub_zero] using
        (le_max_left (m k - a * e k - b * q k) 0)
  have hi := (Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)).trans hb
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,nq,ne,nm] at hi
  unfold a at hi
  linarith only [hi]

theorem hinge_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2, rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (q e : K → ℝ) (hq : ∀ k, 0 ≤ q k) (he : ∀ k, 0 ≤ e k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (bounds : ∀ u ∈ xs, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∃ b, loss q e (payload (m u)) a b ≤ (1-a)*(1-b)) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := K
    I := K × K
    prob := fun j => q j.1 * e j.2
    nonneg := fun j => mul_nonneg (hq j.1) (he j.2)
    norm := ?_
    offer := fun j b => if b then j.1 else j.2
    reply := rep
    mass := m
    pos := hm
    one := nm
    forced := ?_
    law := law
  }⟩
  · simp [Fintype.sum_prod_type,← Finset.mul_sum,ne,nq]
  · intro u hu A
    rw [prod_set,payload_set]
    exact hinge_cut q e _ hq nq ne (by rw [payload_sum,nm u hu]) (bounds u hu) A

#print axioms hinge_offers
end
end N18
