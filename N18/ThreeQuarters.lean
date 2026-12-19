import N18.Sharpen
import N18.Tilted
import N18.BudgetCaps

/-!
# A single bit suffices whenever the larger Schmidt probability is at least 3/4
-/
namespace N18
namespace Radial
open MeasureTheory
open scoped Classical
noncomputable section

variable {p : ℝ} (d : Finset Direction)

theorem offer_wedge (hp : 1/2 < p) (hq : p < 1)
    (hc : 1/2 ≤ bias p) (hc' : bias p ≤ 31/50)
    {xs ys : Finset Direction} (h : pole ∈ d)
    (hu : ∀ u ∈ xs, ∀ a, steer hp hq u a ∈ d) (hy : ys ⊆ d) :
    Nonempty (Offers p xs ys) := by
  let P := toProbes d
  have hq0 := P.density_nonneg pole
  have hq1 := P.unit pole h
  obtain ⟨e,he0,he1,he⟩ := padded_envelope _ _ hq0 hq1
    (secondary_pos d hp hq hc hc' h) (secondary_sum d hp hq hc h)
  refine tilted_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u h => P.bornMass_unit hp hq u (hu u h))
    (fun u h v hv => P.bornMass_law hp hq u (hu u h) v (hy hv)) _ e
    hq0 he0 hq1 he1 ?_
  intro u hx
  have hub (i : P.Label) : halfWeight d (room p) i ≤ e i + rate (bias p) * P.density pole i := by
    have hh := he i
    have hr : 0 ≤ refund d i := by
      unfold refund
      split
      · exact div_nonneg (weight_nonneg _ _ (twins_pos _ _)) (by norm_num)
      · exact le_rfl
    unfold secondary at hh
    dsimp only [P]
    linarith only [hr,hh]
  refine ⟨bias p,rate (bias p),halfWeight d (remainder p u),fun i => ?_,
    fun i => ?_,fun i => ?_,fun a ha ha' => ?_⟩
  · erw [payload,P.density_split hp hq,halfWeight,weight_remainder d hp hq i.1 u h (hu u hx)]
    rw [Probes.density,mul_max_of_nonneg _ _ (bias_pos hp).le,mul_zero,
      mul_left_comm (bias p) (sign i.2),← mul_assoc]
  · exact div_nonneg (weight_nonneg d _ (fun _ => le_max_right _ _)) (by norm_num)
  · exact le_trans (div_le_div_of_nonneg_right
      (weight_le d i.1 (remainder_int p u) (room_int p)
        (room_envelope hp hq u)) (by norm_num : (0:ℝ) ≤ 2)) (hub i)
  obtain ⟨g,hg,hn,hl,hr⟩ := common_exists hp hq hc hc' u ha ha'
  refine ⟨halfWeight d g,by rw [halfWeight_sum d hg]; exact hn,fun i => ?_,fun i => ?_⟩
  · have hh := weight_le d i.1 (hg.const_mul a) (remainder_int p u) hl
    change weight d i.1 (fun x => a * g x) ≤ _ at hh
    erw [weight_mul] at hh
    unfold halfWeight
    linarith only [hh]
  · have hh := weight_le d i.1 (hg.const_mul (1-a)) ((room_int p).sub (remainder_int p u)) hr
    change weight d i.1 (fun x => (1-a) * g x) ≤
      weight d i.1 (fun x => room p x - remainder p u x) at hh
    erw [weight_mul,weight_sub d i.1 (room_int p) (remainder_int p u)] at hh
    have he' := hub i
    unfold halfWeight at he' ⊢
    linarith only [hh,he']

end
end Radial

theorem three_quarters {p : ℝ} (h : 3/4 ≤ p) (hq : p < 1) : OneBit p := by
  classical
  have hp : 1/2 < p := by linarith
  have hc : 1/2 ≤ bias p := by unfold bias; linarith
  by_cases hc' : bias p ≤ 31/50
  swap
  · exact improved hp hq (by nlinarith)
  apply of_offers
  intro xs ys
  let g (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image g)
  apply Radial.offer_wedge d hp hq hc hc' (by simp [d])
  · intro u hu a
    have hj : g (u,a) ∈ (xs ×ˢ Finset.univ).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  · intro v hv
    simp [d,hv]

#print axioms three_quarters
end N18
