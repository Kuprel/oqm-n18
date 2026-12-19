import N18.Coupled.Cells

/-! # A sufficient integral test for the dependent pair -/
namespace N18.Coupled
open Radial MeasureTheory
open scoped Classical
noncomputable section

def upper (p : ℝ) (u : Direction) (a b g : ℝ) (x : E) :=
  topFee p u x - a * lift (N (bias p)) x - b * lift Q x - g * lift F x
def lower (p : ℝ) (u : Direction) (a v : ℝ) (x : E) :=
  remainder p u x - a * lift (S (bias p)) x - v * lift H x

theorem upper_int (p : ℝ) (u : Direction) (a b g : ℝ) : Integrable (upper p u a b g) :=
  (((topFee_int p u).sub ((meanN _).int.const_mul a)).sub
    (meanQ.int.const_mul b)).sub (meanF.int.const_mul g)
theorem lower_int (p : ℝ) (u : Direction) (a v : ℝ) : Integrable (lower p u a v) :=
  ((remainder_int p u).sub ((meanS _).int.const_mul a)).sub (meanH.int.const_mul v)

def price (p : ℝ) (u : Direction) (a v b g : ℝ) (x : E) :=
  max (lower p u a v x) 0 + max (upper p u a b g x) 0

def average (p : ℝ) (u : Direction) (a v b g : ℝ) :=
  (∫ x, price p u a v b g x) / (2 * total pole)

theorem price_int (p : ℝ) (u : Direction) (a v b g : ℝ) : Integrable (price p u a v b g) :=
  (lower_int _ _ _ _).pos_part.add (upper_int _ _ _ _ _).pos_part

variable {p : ℝ} (d : Finset Direction)

theorem compare_cell (hp : 1/2 < p) (hq : p < 1) (u : Direction) (k : Pattern d)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a v b g : ℝ) :
    (∑ j : Bool, max (payload ((toProbes d).bornMass hp hq u) (k,j) -
      a * draw d (bias p) (k,j) - b * top d Q (k,j) -
        g * top d F (k,j) - v * bot d H (k,j)) 0)
      ≤ weight d k (price p u a v b g) / 2 := by
  have wt : weight d k (upper p u a b g) =
      weight d k (topFee p u) - a * weight d k (lift (N (bias p))) -
      b * weight d k (lift Q) - g * weight d k (lift F) := by
    unfold upper
    erw [weight_sub d k (((topFee_int p u).sub ((meanN _).int.const_mul a)).sub
           (meanQ.int.const_mul b)) (meanF.int.const_mul g),
      weight_sub d k ((topFee_int p u).sub ((meanN _).int.const_mul a))
         (meanQ.int.const_mul b),
      weight_sub d k (topFee_int p u) ((meanN _).int.const_mul a),weight_mul,
      weight_mul,weight_mul]
  have wb : weight d k (lower p u a v) =
      weight d k (remainder p u) - a * weight d k (lift (S (bias p))) -
      v * weight d k (lift H) := by
    unfold lower
    erw [weight_sub d k ((remainder_int p u).sub ((meanS _).int.const_mul a))
         (meanH.int.const_mul v),
      weight_sub d k (remainder_int p u) ((meanS _).int.const_mul a),weight_mul,weight_mul]
  have h := add_le_add (weight_pospart d k (lower_int p u a v))
    (weight_pospart d k (upper_int p u a b g))
  rw [← add_div,← weight_add d k (lower_int p u a v).pos_part (upper_int p u a b g).pos_part] at h
  rw [wt,wb] at h
  apply le_trans _ h
  rw [Fintype.sum_bool,paired_fee d hp hq u k hz hu,paired_fee d hp hq u k hz hu]
  cases hj : answer d k pole <;>
    simp only [top,bot,draw,halfWeight,hj,Bool.false_eq_true,
      Bool.true_eq_false,↓reduceIte,mul_zero,sub_zero,sub_div,mul_div_assoc] <;>
    first | exact le_rfl | exact (add_comm _ _).le

theorem cost_le (hp : 1/2 < p) (hq : p < 1) (u : Direction)
    (hz : pole ∈ d) (hu : ∀ s, steer hp hq u s ∈ d) (a v b g : ℝ) :
    cost (top d Q) (draw d (bias p)) (top d F) (bot d H)
      (payload ((toProbes d).bornMass hp hq u)) a v b g ≤ average p u a v b g := by
  rw [cost,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun k _ => compare_cell d hp hq u k hz hu a v b g)).trans ?_
  erw [← Finset.sum_div,weight_total d (price_int _ _ _ _ _ _),average]
  exact le_of_eq (by ring)

theorem of_average (hp : 1/2 < p) (hq : p < 1) (hc : 0.2 ≤ bias p) (hupp : bias p ≤ 1/4)
    (test : ∀ u : Direction, ∀ a v, Range (1/4) a v →
      ∃ b g, average p u a v b g ≤ (1-a)*(1-b)+v*g) : OneBit p := by
  classical
  apply of_offers
  intro xs ys
  let t (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image t)
  have h (u : Direction) (hu : u ∈ xs) (j : Bool) : steer hp hq u j ∈ d := by
    have hj : t (u,j) ∈ (xs ×ˢ Finset.univ).image t :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  let P := toProbes d
  refine pair_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u hu => P.bornMass_unit hp hq u (h u hu))
    (fun u hu v hv => P.bornMass_law hp hq u (h u hu) v (by simp [d,hv]))
    (1/4) _ _ _ _ (first_pos d) (top_sum d meanQ) (draw_sum d _) (top_sum d meanF)
    (bot_sum d meanH) (fun i => (first_bounds d i).1) (fun i => (first_bounds d i).2)
    (fun i => (draw_bounds d hc hupp i).1) (fun i => (draw_bounds d hc hupp i).2) ?_
  intro u hu a v hv
  obtain ⟨b,g,hb⟩ := test u a v hv
  exact ⟨b,g,(cost_le d hp hq u (by simp [d]) (h u hu) a v b g).trans hb⟩

#print axioms of_average
end
end N18.Coupled
