import N18.Budget

/-!
# The resulting one-bit strategy
-/
namespace N18
namespace Radial
open MeasureTheory
open scoped Classical
noncomputable section

variable {p : ℝ} (d : Finset Direction)

def proposal (p : ℝ) (i : (toProbes d).Label) :=
  halfWeight d (avail p) i - budget p * (toProbes d).density pole i

theorem proposal_pos (hp : 1/2 < p) (hq : p < 1) (h : pole ∈ d)
    (i : (toProbes d).Label) : 0 ≤ proposal d p i := by
  let k : Pattern d := i.1
  have he : (toProbes d).density pole i ≤ |(toProbes d).L k pole| := by
    rw [Probes.density]
    refine max_le ?_ (abs_nonneg _)
    cases hv : i.2
    · simpa [sign] using neg_le_abs ((toProbes d).L k pole)
    · simpa [sign] using le_abs_self ((toProbes d).L k pole)
  have hz : (1 - bias p) * |(toProbes d).L k pole| ≤ weight d k (avail p) := by
    rw [← weight_abs d k _ h,← weight_mul]
    apply weight_le d k ((int_charge pole).abs.const_mul _) (avail_int p)
    intro x
    unfold avail
    have hm : |charge pole x| ≤ major p x := by
      simpa [amp,pole] using major_bound hp hq pole x
    linarith
  unfold proposal halfWeight
  change 0 ≤ weight d k (avail p) / 2 - _
  linarith only [hz,mul_le_mul_of_nonneg_left he (budget_pos hp hq),
    mul_le_mul_of_nonneg_right (budget_le hp hq) (abs_nonneg ((toProbes d).L k pole))]

theorem proposal_sum (hp : 1/2 < p) (hq : p < 1) (h : pole ∈ d)
    (h' : 40 ≤ 61 * bias p ^ 2 + 27 * bias p) :
    ∑ i, proposal d p i ≤ 1 := by
  unfold proposal
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,halfWeight_sum d (avail_int p),
    (toProbes d).unit pole h]
  linarith only [budget_bound hp hq h']

theorem offer_fine (hp : 1/2 < p) (hq : p < 1)
    (h' : 40 ≤ 61 * bias p ^ 2 + 27 * bias p)
    {xs ys : Finset Direction} (h : pole ∈ d)
    (hu : ∀ u ∈ xs, ∀ a, steer hp hq u a ∈ d) (hy : ys ⊆ d) :
    Nonempty (Offers p xs ys) := by
  let P := toProbes d
  have hq0 := P.density_nonneg pole
  have hq1 := P.unit pole h
  obtain ⟨e,he0,he1,he⟩ := padded_envelope _ _ hq0 hq1
    (proposal_pos d hp hq h) (proposal_sum d hp hq h h')
  refine overlap_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u h => P.bornMass_unit hp hq u (hu u h))
    (fun u h v hv => P.bornMass_law hp hq u (hu u h) v (hy hv)) _ e
    hq0 he0 hq1 he1 ?_
  intro u hx
  have hi := margin_int hp hq u
  refine ⟨bias p,budget p,halfWeight d (remainder p u),halfWeight d (margin p u),
    fun i => ?_,?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · erw [payload,P.density_split hp hq,halfWeight,weight_remainder d hp hq i.1 u h (hu u hx)]
    rw [Probes.density,mul_max_of_nonneg _ _ (bias_pos hp).le,mul_zero,
      mul_left_comm (bias p) (sign i.2),← mul_assoc]
  · rw [halfWeight_sum d hi]
    exact margin_total hp hq u
  · exact div_nonneg (weight_nonneg d _ (fun _ => le_max_right _ _)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (weight_le d _ hi (remainder_int p u) (fun x => (margin_bounds hp hq u x).2)) (by norm_num)
  · have ha := weight_le d i.1 hi ((avail_int p).sub (remainder_int p u))
      (fun x => (margin_bounds hp hq u x).1)
    have hb := he i
    unfold proposal halfWeight at hb
    change weight d i.1 (margin p u) ≤
      weight d i.1 (fun x => avail p x - remainder p u x) at ha
    rw [weight_sub d i.1 (avail_int p) (remainder_int p u)] at ha
    unfold halfWeight
    dsimp only [P]
    linarith only [ha,hb]

end
end Radial

theorem improved {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (h : 40 ≤ 61 * bias p ^ 2 + 27 * bias p) : OneBit p := by
  classical
  apply of_offers
  intro xs ys
  let g (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert pole (ys ∪ (xs ×ˢ Finset.univ).image g)
  apply Radial.offer_fine d hp hq h (by simp [d])
  · intro u hu a
    have hj : g (u,a) ∈ (xs ×ˢ Finset.univ).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
  · intro v hv
    simp [d,hv]

#print axioms improved
end N18
