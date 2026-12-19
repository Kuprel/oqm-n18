import N18.Extension.Laws

/-!
# Reducing the new pair of offers to a scalar integral

The angular cells, response tables and steering law are the ones from the
earlier bound. Only the two proposal laws have changed.
-/

namespace N18.Extension
open Radial MeasureTheory
open scoped Classical
noncomputable section

variable {c : ℝ} (d : Finset Direction)

def firstDraw (c : ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (primary c) i else 0

def nextDraw (c : ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (north c) i else halfWeight d (south c) i

theorem first_nonneg (hc : 0 < c) (hu : c ≤ 3/10) (i : (toProbes d).Label) :
    0 ≤ firstDraw d c i := by
  unfold firstDraw
  split
  · exact div_nonneg (weight_nonneg d _ (primary_pos hc hu)) (by norm_num)
  · exact le_rfl

theorem next_nonneg (hu : c ≤ 3/10) (i : (toProbes d).Label) : 0 ≤ nextDraw d c i := by
  unfold nextDraw
  split
  · exact div_nonneg (weight_nonneg d _ (north_pos _)) (by norm_num)
  · exact div_nonneg (weight_nonneg d _ (south_pos hu)) (by norm_num)

theorem first_sum (hc : 0 < c) (hu : c ≤ 3/10) : ∑ i, firstDraw d c i = 1 := by
  have he (k : Pattern d) :
      ∑ a : Bool, firstDraw d c (k,a) = weight d k (primary c) / 2 := by
    cases h : answer d k pole <;> simp [firstDraw,halfWeight,h]
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
  erw [← Finset.sum_div,weight_total d (primary_int c),primary_total hc hu,
    mul_div_cancel_right₀ _ (total_pos pole).ne']
  norm_num

theorem next_sum (hc : 0 < c) (hu : c ≤ 3/10) : ∑ i, nextDraw d c i = 1 := by
  have he (k : Pattern d) :
      ∑ a : Bool, nextDraw d c (k,a) = (weight d k (north c) + weight d k (south c)) / 2 := by
    cases h : answer d k pole <;> simp [nextDraw,halfWeight,h] <;> ring
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
  erw [← Finset.sum_div,Finset.sum_add_distrib,weight_total d (north_int c),
    weight_total d (south_int c),north_total hc hu,south_total]
  field_simp [(total_pos pole).ne']
  ring

def upperPart (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  topFee p u x - a * north (bias p) x - b * primary (bias p) x
def lowerPart (p : ℝ) (u : Direction) (a : ℝ) (x : E) :=
  remainder p u x - a * south (bias p) x

theorem upperPart_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (upperPart p u a b) :=
  ((topFee_int p u).sub ((north_int _).const_mul a)).sub ((primary_int _).const_mul b)
theorem lowerPart_int (p : ℝ) (u : Direction) (a : ℝ) : Integrable (lowerPart p u a) :=
  (remainder_int p u).sub ((south_int _).const_mul a)


def chargeCost (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  max (lowerPart p u a x) 0 + max (upperPart p u a b x) 0

def meanCost (p : ℝ) (u : Direction) (a b : ℝ) :=
  (∫ x, chargeCost p u a b x) / (2 * total pole)

theorem chargeCost_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (chargeCost p u a b) :=
  (lowerPart_int _ _ _).pos_part.add (upperPart_int _ _ _ _).pos_part

theorem compare_cell (hp : 1/2 < p) (hq : p < 1) (u : Direction) (k : Pattern d)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a b : ℝ) :
    (∑ j : Bool, max (payload ((toProbes d).bornMass hp hq u) (k,j) -
      a * nextDraw d (bias p) (k,j) - b * firstDraw d (bias p) (k,j)) 0)
      ≤ weight d k (chargeCost p u a b) / 2 := by
  have wt : weight d k (upperPart p u a b) =
      weight d k (topFee p u) - a * weight d k (north (bias p)) -
      b * weight d k (primary (bias p)) := by
    unfold upperPart
    erw [weight_sub d k ((topFee_int p u).sub ((north_int _).const_mul a))
         ((primary_int _).const_mul b),
      weight_sub d k (topFee_int p u) ((north_int _).const_mul a),weight_mul,weight_mul]
  have wb : weight d k (lowerPart p u a) =
      weight d k (remainder p u) - a * weight d k (south (bias p)) := by
    unfold lowerPart
    erw [weight_sub d k (remainder_int p u) ((south_int _).const_mul a),weight_mul]
  have h := add_le_add (weight_pospart d k (lowerPart_int p u a))
    (weight_pospart d k (upperPart_int p u a b))
  rw [← add_div,← weight_add d k (lowerPart_int p u a).pos_part (upperPart_int p u a b).pos_part] at h
  rw [wt,wb] at h
  apply le_trans _ h
  rw [Fintype.sum_bool, paired_fee d hp hq u k hz hu,paired_fee d hp hq u k hz hu]
  cases hj : answer d k pole <;>
    simp only [firstDraw,nextDraw,halfWeight,hj,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,mul_zero,sub_zero,sub_div,mul_div_assoc] <;>
    first | exact le_rfl | exact (add_comm _ _).le

theorem loss_le_meanCost (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a b : ℝ) :
    loss (firstDraw d (bias p)) (nextDraw d (bias p)) (payload ((toProbes d).bornMass hp hq u)) a b
      ≤ meanCost p u a b := by
  rw [loss,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun k _ => compare_cell d hp hq u k hz hu a b)).trans ?_
  erw [← Finset.sum_div,weight_total d (chargeCost_int _ _ _ _),meanCost]
  exact le_of_eq (by ring)


theorem of_meanCost {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hupp : bias p ≤ 3/10)
    (test : ∀ u : Direction, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∃ b, meanCost p u a b ≤ (1-a)*(1-b)) : OneBit p := by
  classical
  have hc := bias_pos hp
  apply of_offers
  intro xs ys
  let g (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image g)
  have h (u : Direction) (hu : u ∈ xs) (j : Bool) : steer hp hq u j ∈ d := by
    have hj : g (u,j) ∈ (xs ×ˢ Finset.univ).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  let P := toProbes d
  refine hinge_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u hu => P.bornMass_unit hp hq u (h u hu))
    (fun u hu v hv => P.bornMass_law hp hq u (h u hu) v (by simp [d,hv]))
    _ _ (first_nonneg d hc hupp) (next_nonneg d hupp) (first_sum d hc hupp) (next_sum d hc hupp) ?_
  intro u hu a ha ha'
  obtain ⟨b,hb⟩ := test u a ha ha'
  exact ⟨b,(loss_le_meanCost d hp hq u (by simp [d]) (h u hu) a b).trans hb⟩

#print axioms of_meanCost
end
end N18.Extension
