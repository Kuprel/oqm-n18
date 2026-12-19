import N18.Offers

/-!
# Two independent proposals

The first proposal is sampled with law q. A second law e dominates what
remains after removing a multiple of q. Both draws are made before the
choice of input. The subset inequality takes care of the bit and Alice's
output at the same time.
-/
namespace N18
open Set
noncomputable section

variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

def payload (m : K × Bool → ℝ) (k : K) : ℝ := m (k,true) + m (k,false)

theorem payload_sum (m : K × Bool → ℝ) :
    ∑ k, payload m k = ∑ i, m i := by
  simp [Fintype.sum_prod_type,payload]

theorem payload_set (m : K × Bool → ℝ) (A : Set K) :
    ∑ i, {i : K × Bool | i.1 ∈ A}.indicator m i = ∑ k, A.indicator (payload m) k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ∈ A <;> simp [payload,h,Set.indicator]

theorem prod_set (q e : K → ℝ) (A : Set K) :
    ∑ j : K × K, {j : K × K | ∀ b : Bool, (if b then j.1 else j.2) ∈ A}.indicator
        (fun j => q j.1 * e j.2) j =
      (∑ k, A.indicator q k) * (∑ k, A.indicator e k) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [Set.indicator, Bool.forall_bool,hi,hj]

theorem cut_of_remainder (q e r : K → ℝ) (B : ℝ) (hq : ∀ k, 0 ≤ q k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1) (nr : ∑ k, r k = 1)
    (lo : ∀ k, B * q k ≤ r k) (hi : ∀ k, r k ≤ B * q k + e k) (A : Set K) :
    (∑ k, A.indicator q k) * (∑ k, A.indicator e k) ≤ ∑ k, A.indicator r k := by
  classical
  let Q := ∑ k, A.indicator q k
  let E := ∑ k, A.indicator e k
  let R := ∑ k, A.indicator r k
  have q0 : 0 ≤ Q :=
    Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun k _ => hq k) _)
  have q1 : Q ≤ 1 := by
    rw [← nq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]
  have r0 : 0 ≤ R - B * Q := by
    apply sub_nonneg.mpr
    unfold R Q
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : k ∈ A <;> simp [h,lo]
  have e0 : E + B * Q - R ≤ B := by
    have tot : ∑ k, (e k + B * q k - r k) = B := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,ne,nq,nr]
      ring
    apply le_trans _ tot.le
    unfold E Q R
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : k ∈ A
    · simp [h]
    · simp only [Set.indicator_of_notMem h]
      linarith [hi k]
  change Q * E ≤ R
  nlinarith only [mul_le_mul_of_nonneg_left e0 q0,
    mul_nonneg (sub_nonneg.mpr q1) r0]

theorem independent_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2, rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (q e : K → ℝ) (hq : ∀ k, 0 ≤ q k) (he : ∀ k, 0 ≤ e k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (bounds : ∀ u ∈ xs, ∃ B : ℝ, ∀ k,
      B * q k ≤ payload (m u) k ∧ payload (m u) k ≤ B * q k + e k) :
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
    obtain ⟨B,hB⟩ := bounds u hu
    exact cut_of_remainder q e _ B hq nq ne (by rw [payload_sum,nm u hu])
      (fun k => (hB k).1) (fun k => (hB k).2) A

theorem padded_envelope (q h : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (nq : ∑ k, q k = 1)
    (hh : ∀ k, 0 ≤ h k) (nh : ∑ k, h k ≤ 1) :
    ∃ e : K → ℝ, (∀ k, 0 ≤ e k) ∧ (∑ k, e k = 1) ∧ (∀ k, h k ≤ e k) := by
  let e := fun k => h k + (1 - ∑ i, h i) * q k
  have he (k) : h k ≤ e k :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr nh) (hq k))
  refine ⟨e,fun k => (hh k).trans (he k),?_,he⟩
  unfold e
  rw [Finset.sum_add_distrib,← Finset.mul_sum,nq]
  ring

#print axioms independent_offers
end
end N18
