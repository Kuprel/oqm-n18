import N18.CrossCuts

/-!
# Coupling two families of replies

The first kind of seed holds two labels from K. The second kind holds one
label from K and one from L. Alice's bit selects one of the two.
-/
namespace N18
open Set
noncomputable section

variable {K L : Type} [Fintype K] [Fintype L]
  {p : ℝ} {xs ys : Finset Direction}

def joinMass (m : K × Bool → ℝ) (n : L × Bool → ℝ) (i : (K ⊕ L) × Bool) : ℝ :=
  Sum.elim (fun k => m (k,i.2)) (fun l => n (l,i.2)) i.1

theorem split_mass (m : K × Bool → ℝ) (n : L × Bool → ℝ)
    (f : (K ⊕ L) × Bool → ℝ) :
    ∑ i, joinMass m n i * f i =
      (∑ i, m i * f (.inl i.1,i.2)) + ∑ j, n j * f (.inr j.1,j.2) := by
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,joinMass]

theorem join_cover (m : K × Bool → ℝ) (n : L × Bool → ℝ)
    (A : Set (K ⊕ L)) :
    ∑ k, A.indicator (payload (joinMass m n)) k =
      (∑ k, (Sum.inl ⁻¹' A).indicator (payload m) k) +
        ∑ l, (Sum.inr ⁻¹' A).indicator (payload n) l := by
  rw [Fintype.sum_sum_type]
  congr 1

theorem joint_trap (q : K → ℝ) (e : L → ℝ) (A : Set K) (B : Set L) :
    ∑ i, {j : K × L | j.1 ∈ A ∧ j.2 ∈ B}.indicator (fun j => q j.1 * e j.2) i =
      (∑ k, A.indicator q k) * (∑ l, B.indicator e l) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i ∈ A <;> by_cases h' : j ∈ B <;> simp [Set.indicator,h,h']

theorem cross_offers
    (R : K → Direction → Bool) (T : L → Direction → Bool)
    (m : Direction → K × Bool → ℝ) (n : Direction → L × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (hn : ∀ u ∈ xs, ∀ j, 0 ≤ n u j)
    (norm : ∀ u ∈ xs, (∑ i, m u i) + ∑ j, n u j = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      (∑ i, m u i * (if (i.2, R i.1 v) = (a,b) then 1 else 0)) +
       (∑ j, n u j * (if (j.2, T j.1 v) = (a,b) then 1 else 0)) = born p u v a b)
    (P : K × K → ℝ) (q : K → ℝ) (e : L → ℝ)
    (hP : ∀ j, 0 ≤ P j) (hq : ∀ k, 0 ≤ q k) (he : ∀ l, 0 ≤ e l)
    (nq : ∑ k, q k = 1) (nP : (∑ j, P j) + ∑ l, e l = 1)
    (cut : ∀ u ∈ xs, crossCut P q (payload (m u)) e (payload (n u))) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := K ⊕ L
    I := (K × K) ⊕ (K × L)
    prob := Sum.elim P (fun j => q j.1 * e j.2)
    nonneg := ?_
    norm := ?_
    offer := Sum.elim (fun j b => if b then .inl j.1 else .inl j.2)
      (fun j b => if b then .inl j.1 else .inr j.2)
    reply := Sum.elim R T
    mass := fun u => joinMass (m u) (n u)
    pos := ?_
    one := ?_
    forced := ?_
    law := ?_
  }⟩
  · rintro (j | j)
    · exact hP j
    · exact mul_nonneg (hq j.1) (he j.2)
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,
      nq] using nP
  · rintro u hu ⟨(i | j),a⟩
    · exact hm u hu (i,a)
    · exact hn u hu (j,a)
  · intro u hu
    simpa using (split_mass (m u) (n u) (fun _ => 1)).trans (by simpa using norm u hu)
  · intro u hu A
    rw [payload_set,join_cover,Fintype.sum_sum_type]
    have h := (crossCut_iff _ _ _ _ _).mp (cut u hu) (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' A)
    rw [← joint_trap] at h
    have aux (k l : K ⊕ L) : (∀ b : Bool, (if b then k else l) ∈ A) ↔ k ∈ A ∧ l ∈ A := by
      simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, and_comm]
    have same {α β : Type} {i : α} {j : β} {U : Set α} {V : Set β} {f : α → ℝ}
        {g : β → ℝ} (eq : i ∈ U ↔ j ∈ V) (eq' : f i = g j) :
        U.indicator f i ≤ V.indicator g j := by
      by_cases hi : i ∈ U
      · rw [indicator_of_mem hi, indicator_of_mem (eq.mp hi),eq']
      · rw [indicator_of_notMem hi, indicator_of_notMem (mt eq.mpr hi)]
    apply le_trans _ h
    apply add_le_add
    · refine Finset.sum_le_sum fun i _ => same ?_ rfl
      exact aux _ _
    · refine Finset.sum_le_sum fun i _ => same ?_ rfl
      exact aux _ _
  · intro u hu v hv a b
    rw [split_mass]
    exact law u hu v hv a b

#print axioms cross_offers
end
end N18
