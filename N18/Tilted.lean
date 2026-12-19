import N18.Rejection

/-!
# A separate overlap test for every subset probability

The auxiliary function may depend on the mass of the cut under the first
proposal. Signed functions are allowed. This lets the two terms be bounded
at different scales.
-/
namespace N18
open Set
noncomputable section

variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

theorem tilted_cut (q e m r : K → ℝ) (B H : ℝ) (hq : ∀ k, 0 ≤ q k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1) (nm : ∑ k, m k = 1)
    (heq : ∀ k, m k = B * q k + r k)
    (hr : ∀ k, 0 ≤ r k) (he : ∀ k, r k ≤ e k + H * q k)
    (test : ∀ a : ℝ, 0 < a → a < 1 → ∃ g : K → ℝ, H ≤ ∑ k, g k ∧
      (∀ k, a * g k ≤ r k) ∧ (∀ k, (1-a) * g k ≤ e k + H * q k - r k))
    (A : Set K) :
    (∑ k, A.indicator q k) * (∑ k, A.indicator e k) ≤ ∑ k, A.indicator m k := by
  classical
  let Q := ∑ k, A.indicator q k
  have hq0 : 0 ≤ Q :=
    Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun k _ => hq k) _)
  have hq1 : Q ≤ 1 := by
    rw [← nq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]
  have h0 := sub_nonneg.mpr hq1
  have aux : ∃ g : K → ℝ, Q * (1-Q) * H ≤ Q * (1-Q) * ∑ k, g k ∧
      (∀ k, Q * g k ≤ r k) ∧ (∀ k, (1-Q) * g k ≤ e k + H * q k - r k) := by
    by_cases h : 0 < Q ∧ Q < 1
    · obtain ⟨g,hg,lo,hi⟩ := test Q h.1 h.2
      exact ⟨g,mul_le_mul_of_nonneg_left hg (mul_nonneg hq0 h0),lo,hi⟩
    have hz : Q*(1-Q) = 0 := by
      push Not at h
      rcases hq0.eq_or_lt with h'|h'
      · rw [← h',zero_mul]
      · rw [le_antisymm hq1 (h h')]; ring
    refine ⟨fun _ => 0,by rw [hz,zero_mul,zero_mul],?_,?_⟩
    · simpa using hr
    · intro k
      rw [mul_zero]
      exact sub_nonneg.mpr (he k)
  obtain ⟨g,ng,lo,hi⟩ := aux
  have hh (k) :
      Q * (e k + H * q k - r k) -
      Q * (1-Q) * g k ≥
      Q * A.indicator e k - A.indicator m k +
      (H * Q + B) * A.indicator q k := by
    by_cases h : k ∈ A
    · simp only [Set.indicator_of_mem h,heq]
      linarith only [mul_le_mul_of_nonneg_left (lo k) h0]
    · simp only [Set.indicator_of_notMem h]
      linarith only [mul_le_mul_of_nonneg_left (hi k) hq0]
  have hnr : ∑ k, r k = 1 - B := by
    simp_rw [heq] at nm
    rw [Finset.sum_add_distrib,← Finset.mul_sum,nq] at nm
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hh k)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,nq,ne,hnr] at hs
  unfold Q at hs ng
  linarith only [hs,ng]

theorem tilted_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2, rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (q e : K → ℝ) (hq : ∀ k, 0 ≤ q k) (he : ∀ k, 0 ≤ e k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (bounds : ∀ u ∈ xs, ∃ (B H : ℝ) (r : K → ℝ),
      (∀ k, payload (m u) k = B * q k + r k) ∧ (∀ k, 0 ≤ r k) ∧
      (∀ k, r k ≤ e k + H * q k) ∧
      ∀ a : ℝ, 0 < a → a < 1 → ∃ g : K → ℝ, H ≤ ∑ k, g k ∧
        (∀ k, a * g k ≤ r k) ∧ (∀ k, (1-a) * g k ≤ e k + H * q k - r k)) :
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
    obtain ⟨B,H,r,heq,hr,he,test⟩ := bounds u hu
    exact tilted_cut q e _ r B H hq nq ne (by rw [payload_sum,nm u hu]) heq hr he test A

#print axioms tilted_offers
end
end N18
