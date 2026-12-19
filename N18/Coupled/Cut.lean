import N18.Hinge

/-!
# A pair of dependent offers

The pair law is q ⊗ e + f ⊗ h where f and h are signed, with both totals
zero. The extra cut coordinate v is the mass under f. Bounds on f give a
polygon of possible (a,v) with a the first-offer probability of the cut.
-/
namespace N18.Coupled
open Set
noncomputable section
variable {K : Type} [Fintype K] {p : ℝ} {xs ys : Finset Direction}

def Range (r a v : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ max (-r*a) (a-1) ≤ v ∧ v ≤ min a (r*(1-a))

def cost (q e f h m : K → ℝ) (a v b d : ℝ) :=
  ∑ k, max (m k - a * e k - b * q k - d * f k - v * h k) 0

theorem coord (r : ℝ) (q f : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (nq : ∑ k, q k = 1) (nf : ∑ k, f k = 0)
    (lo : ∀ k, -r * q k ≤ f k) (hi : ∀ k, f k ≤ q k) (A : Set K) :
    Range r (∑ k, A.indicator q k) (∑ k, A.indicator f k) := by
  have bound (B : Set K) :
      -r * (∑ k, B.indicator q k) ≤ ∑ k, B.indicator f k ∧
      (∑ k, B.indicator f k) ≤ (∑ k, B.indicator q k) := by
    rw [Finset.mul_sum]
    constructor <;> apply Finset.sum_le_sum <;> intro i _ <;>
      by_cases h : i ∈ B <;> simp only [Set.indicator,h,↓reduceIte,mul_zero] <;>
      first | exact lo i | exact hi i | exact le_rfl
  have diff (g : K → ℝ) :
      (∑ k, Aᶜ.indicator g k) = (∑ k, g k) - ∑ k, A.indicator g k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ A <;> simp [h]
  have c := bound Aᶜ
  rw [diff,diff,nq,nf] at c
  refine ⟨Finset.sum_nonneg (fun _ _ => Set.indicator_nonneg (fun k _ => hq k) _),
    ?_,max_le (bound A).1 ?_, le_min (bound A).2 ?_⟩
  · rw [← nq]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h,hq]
  · linarith only [c.2]
  · linarith only [c.1]

theorem cut (r : ℝ) (q e f h m : K → ℝ)
    (hq : ∀ k, 0 ≤ q k) (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (nf : ∑ k, f k = 0) (nh : ∑ k, h k = 0) (nm : ∑ k, m k = 1)
    (lo : ∀ k, -r * q k ≤ f k) (hi : ∀ k, f k ≤ q k)
    (test : ∀ a v, Range r a v → ∃ b d, cost q e f h m a v b d ≤ (1-a)*(1-b)+v*d)
    (A : Set K) :
    (∑ k, A.indicator q k) * (∑ k, A.indicator e k) +
    (∑ k, A.indicator f k) * (∑ k, A.indicator h k) ≤ ∑ k, A.indicator m k := by
  let a := ∑ k, A.indicator q k
  let v := ∑ k, A.indicator f k
  obtain ⟨b,d,hb⟩ := test a v (coord r q f hq nq nf lo hi A)
  have he (k) :
      (m k - a * e k - b * q k - d * f k - v * h k) + a * A.indicator e k +
        b * A.indicator q k + d * A.indicator f k + v * A.indicator h k -
          A.indicator m k ≤ max (m k - a * e k - b * q k - d * f k - v * h k) 0 := by
    by_cases ha : k ∈ A
    · simp only [Set.indicator_of_mem ha]
      linarith only [le_max_right (m k - a * e k - b * q k - d * f k - v * h k) 0]
    · simpa only [Set.indicator_of_notMem ha,mul_zero,add_zero,sub_zero] using
        (le_max_left (m k - a * e k - b * q k - d * f k - v * h k) 0)
  have ht := (Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)).trans hb
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,nq,ne,nf,nh,nm] at ht
  unfold a v at ht
  linarith only [ht]

theorem draw_pos {q e f h r : ℝ} (hq : 0 ≤ q)
    (hl : -r * q ≤ f) (hu : f ≤ q)
    (hl' : 0 ≤ e+h) (hu' : 0 ≤ e-r*h) : 0 ≤ q*e+f*h := by
  rcases le_total h 0 with hn|hn
  · linarith only [mul_le_mul_of_nonpos_right hu hn,mul_nonneg hq hl']
  · linarith only [mul_le_mul_of_nonneg_right hl hn,mul_nonneg hq hu']

theorem pair_offers (rep : K → Direction → Bool) (m : Direction → K × Bool → ℝ)
    (hm : ∀ u ∈ xs, ∀ i, 0 ≤ m u i)
    (nm : ∀ u ∈ xs, ∑ i, m u i = 1)
    (law : ∀ u ∈ xs, ∀ v ∈ ys, ∀ a b,
      ∑ i, m u i * (if (i.2, rep i.1 v) = (a,b) then 1 else 0) = born p u v a b)
    (r : ℝ) (q e f h : K → ℝ) (hq : ∀ k, 0 ≤ q k)
    (nq : ∑ k, q k = 1) (ne : ∑ k, e k = 1)
    (nf : ∑ k, f k = 0) (nh : ∑ k, h k = 0)
    (lo : ∀ k, -r * q k ≤ f k) (hi : ∀ k, f k ≤ q k)
    (lo' : ∀ k, 0 ≤ e k + h k) (hi' : ∀ k, 0 ≤ e k - r*h k)
    (test : ∀ u ∈ xs, ∀ a v, Range r a v →
      ∃ b d, cost q e f h (payload (m u)) a v b d ≤ (1-a)*(1-b)+v*d) :
    Nonempty (Offers p xs ys) := by
  refine ⟨{
    K := K
    I := K × K
    prob := fun j => q j.1 * e j.2 + f j.1 * h j.2
    nonneg := fun j => draw_pos (hq j.1) (lo j.1) (hi j.1) (lo' j.2) (hi' j.2)
    norm := ?_
    offer := fun j b => if b then j.1 else j.2
    reply := rep
    mass := m
    pos := hm
    one := nm
    forced := ?_
    law := law
  }⟩
  · simp [Fintype.sum_prod_type,Finset.sum_add_distrib,← Finset.mul_sum,ne,nq,nh]
  · intro u hu A
    rw [payload_set]
    apply le_trans _ (cut r q e f h _ hq nq ne nf nh (by rw [payload_sum,nm u hu]) lo hi (test u hu) A)
    rw [← prod_set,← prod_set,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ {j : K × K | ∀ b : Bool, (if b then j.1 else j.2) ∈ A}
    · simp only [Set.indicator_of_mem hj, le_refl]
    · simp only [Set.indicator_of_notMem hj, add_zero, le_refl]

#print axioms pair_offers
end
end N18.Coupled



