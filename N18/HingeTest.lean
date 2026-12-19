import N18.HingeCost

/-!
# The integral test implies the simultaneous simulation
-/

namespace N18
namespace Radial
open MeasureTheory
open scoped Classical
noncomputable section
variable {a b p : ℝ} (d : Finset Direction)

theorem weight_pospart (k : Pattern d) {f : E → ℝ} (hf : Integrable f) :
    max (weight d k f / 2) 0 ≤ weight d k (fun x => max (f x) 0) / 2 :=
  max_le (div_le_div_of_nonneg_right
    (weight_le d k hf hf.pos_part (fun _ => le_max_left _ _)) (by norm_num))
    (div_nonneg (weight_nonneg _ _ (fun _ => le_max_right _ _)) (by norm_num))

theorem cell_hinge (hp : 1/2 < p) (hq : p < 1) (u : Direction) (k : Pattern d)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a b : ℝ) :
    (∑ j : Bool, max (payload ((toProbes d).bornMass hp hq u) (k,j) -
      a * draw2 d (bias p) (k,j) - b * draw1 d (bias p) (k,j)) 0)
      ≤ weight d k (bill p u a b) / 2 := by
  have wt : weight d k (above p u a b) =
      weight d k (topFee p u) - a * weight d k (north2 (bias p)) -
      b * weight d k (slopeLaw (bias p)) := by
    unfold above
    erw [weight_sub d k ((topFee_int p u).sub ((north2_int _).const_mul a))
         ((slope_int _).const_mul b),
      weight_sub d k (topFee_int p u) ((north2_int _).const_mul a),weight_mul,weight_mul]
  have wb : weight d k (below p u a) =
      weight d k (remainder p u) - a * weight d k (south2 (bias p)) := by
    unfold below
    erw [weight_sub d k (remainder_int p u) ((south2_int _).const_mul a),weight_mul]
  have h := add_le_add (weight_pospart d k (below_int p u a))
    (weight_pospart d k (above_int p u a b))
  rw [← add_div,← weight_add d k (below_int p u a).pos_part (above_int p u a b).pos_part] at h
  erw [← funext (bill_eq p u a b)] at h
  rw [wt,wb] at h
  apply le_trans _ h
  rw [Fintype.sum_bool, paired_fee d hp hq u k hz hu,paired_fee d hp hq u k hz hu]
  cases hj : answer d k pole <;>
    simp only [draw1,draw2,halfWeight,hj,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,mul_zero,sub_zero,sub_div,mul_div_assoc] <;>
    first | exact le_rfl | exact (add_comm _ _).le

theorem loss_le_balance (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a b : ℝ) :
    loss (draw1 d (bias p)) (draw2 d (bias p)) (payload ((toProbes d).bornMass hp hq u)) a b
      ≤ balance p u a b := by
  rw [loss,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun k _ => cell_hinge d hp hq u k hz hu a b)).trans ?_
  erw [← Finset.sum_div,weight_total d (bill_int _ _ _ _),balance]
  exact le_of_eq (by ring)

end
end Radial

open Radial in
theorem of_balance {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (test : ∀ u : Direction, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∃ b, balance p u a b ≤ (1-a)*(1-b)) : OneBit p := by
  classical
  have hc := bias_pos hp
  have hc' : bias p < 1 := by unfold bias; linarith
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
    _ _ (draw1_nonneg d hc) (draw2_nonneg d hc') (draw1_sum d hc hc') (draw2_sum d hc hc') ?_
  intro u hu a ha ha'
  obtain ⟨b,hb⟩ := test u a ha ha'
  exact ⟨b,(loss_le_balance d hp hq u (by simp [d]) (h u hu) a b).trans hb⟩

#print axioms of_balance
end N18
