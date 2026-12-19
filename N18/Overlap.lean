import N18.Rejection

/-!
# Using overlap in two independent proposals

Write the desired law as B q + r. The simple acceptance test asks for
r ≤ e. Here e can be smaller than r on part of the space, provided the
overlap between r and e + H q - r has total mass at least H.
-/
namespace N18
open Set
noncomputable section

variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

theorem overlap_cut (q e m r g : K → ℝ) (B H : ℝ) (hq : ∀ k, 0 ≤ q k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1) (nm : ∑ k, m k = 1)
    (heq : ∀ k, m k = B * q k + r k)
    (ng : H ≤ ∑ k, g k) (hg : ∀ k, 0 ≤ g k)
    (lo : ∀ k, g k ≤ r k) (hi : ∀ k, g k ≤ e k + H * q k - r k)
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
  have hh (k) :
      Q * (e k + H * q k - r k) -
      Q * (1-Q) * g k ≥
      Q * A.indicator e k - A.indicator m k +
      (H * Q + B) * A.indicator q k := by
    by_cases h : k ∈ A
    · simp only [Set.indicator_of_mem h,heq]
      linarith only [mul_le_mul_of_nonneg_left (lo k) h0,
        mul_nonneg (sq_nonneg (1-Q)) (hg k)]
    · simp only [Set.indicator_of_notMem h]
      linarith only [mul_le_mul_of_nonneg_left (hi k) hq0,
        mul_nonneg (sq_nonneg Q) (hg k)]
  have hnr : ∑ k, r k = 1 - B := by
    simp_rw [heq] at nm
    rw [Finset.sum_add_distrib,← Finset.mul_sum,nq] at nm
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hh k)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,nq,ne,hnr] at hs
  unfold Q at hs hq0 h0
  linarith only [hs,mul_le_mul_of_nonneg_left ng (mul_nonneg hq0 h0)]

theorem overlap_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2, rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (q e : K → ℝ) (hq : ∀ k, 0 ≤ q k) (he : ∀ k, 0 ≤ e k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (bounds : ∀ u ∈ xs, ∃ (B H : ℝ) (r g : K → ℝ),
      (∀ k, payload (m u) k = B * q k + r k) ∧ H ≤ ∑ k, g k ∧
      (∀ k, 0 ≤ g k) ∧ (∀ k, g k ≤ r k) ∧ (∀ k, g k ≤ e k + H * q k - r k)) :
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
    obtain ⟨B,H,r,g,heq,ng,hg,lo,hi⟩ := bounds u hu
    exact overlap_cut q e _ r g B H hq nq ne (by rw [payload_sum,nm u hu]) heq ng hg lo hi A

#print axioms overlap_offers
end
end N18
