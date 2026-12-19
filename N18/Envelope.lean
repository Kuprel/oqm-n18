import N18.Coordinates
import N18.Rejection

/-!
# From projection bounds to simulation

The law of a shared reply has an input-independent part and a remainder.
A single envelope of mass at most one suffices to offer the latter.
-/
namespace N18
noncomputable section
variable {p : ℝ} {d : Finset Direction}

theorem bias_pos (hp : 1/2 < p) : 0 < bias p := by unfold bias; linarith

theorem bias_le (hq : p < 1) : bias p ≤ 1 := by unfold bias; linarith

theorem scale_nonneg (p : ℝ) : 0 ≤ scale p := by unfold scale; positivity

namespace Probes
variable (P : Probes d) (hp : 1/2 < p) (hq : p < 1)

def envelope (p : ℝ) (r : P.K → ℝ) (i : P.Label) :=
  (r i.1 - bias p * |P.L i.1 pole|) / 2

theorem envelope_sum (h : pole ∈ d) (r : P.K → ℝ) (hr : ∑ k, r k ≤ 1 + bias p) :
    ∑ i, P.envelope p r i ≤ 1 := by
  have e (k : P.K) : ∑ a : Bool, P.envelope p r (k,a) = r k - bias p * |P.L k pole| := by
    rw [Fintype.sum_bool]
    simp only [envelope]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,P.norm _ h]
  linarith

theorem payload_bounds (r : P.K → ℝ)
    (hz : ∀ k, |P.L k pole| ≤ r k) (u : Direction)
    (hu : ∀ k, |P.axial p u k| ≤ r k) (i : P.Label) :
    bias p * P.density pole i ≤ payload (P.bornMass hp hq u) i ∧
    payload (P.bornMass hp hq u) i ≤ bias p * P.density pole i + P.envelope p r i := by
  have hb := (bias_pos hp).le
  have hb' : bias p * |P.L i.1 pole| ≤ r i.1 :=
    le_trans (mul_le_of_le_one_left (abs_nonneg _) (bias_le hq)) (hz _)
  have he : bias p * P.density pole i =
      max (sign i.2 * bias p * P.L i.1 pole) 0 := by
    rw [density,mul_max_of_nonneg _ _ hb,mul_zero,mul_left_comm,← mul_assoc]
  rw [he,payload,P.density_split hp hq,envelope]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (le_max_right _ _) (by norm_num))
  · exact add_le_add_right (div_le_div_of_nonneg_right
      (max_le (sub_le_sub (hu _) le_rfl) (sub_nonneg.mpr hb')) (by norm_num)) _

theorem offers_of_radius {xs ys : Finset Direction} (h : pole ∈ d)
    (hs : ∀ u ∈ xs, ∀ a, steer hp hq u a ∈ d) (hy : ys ⊆ d)
    (r : P.K → ℝ) (hr : ∑ k, r k ≤ 1 + bias p)
    (hz : ∀ k, |P.L k pole| ≤ r k)
    (hu : ∀ u ∈ xs, ∀ k, |P.axial p u k| ≤ r k) :
    Nonempty (Offers p xs ys) := by
  have he (i) : 0 ≤ P.envelope p r i := by
    refine div_nonneg (sub_nonneg.mpr (le_trans ?_ (hz i.1))) (by norm_num)
    exact mul_le_of_le_one_left (abs_nonneg _) (bias_le hq)
  obtain ⟨e,he0,he1,hdom⟩ := padded_envelope _ _ (P.density_nonneg pole) (P.unit pole h)
    he (P.envelope_sum h r hr)
  refine independent_offers P.response (P.bornMass hp hq)
    (fun u _ => P.bornMass_nonneg hp hq u)
    (fun u h => P.bornMass_unit hp hq u (hs u h))
    (fun u h v hv => P.bornMass_law hp hq u (hs u h) v (hy hv)) _ e
    (P.density_nonneg pole) he0 (P.unit pole h) he1 ?_
  intro u hx
  refine ⟨bias p, fun i => ?_⟩
  have B := P.payload_bounds hp hq r hz u (hu u hx) i
  exact ⟨B.1,B.2.trans (add_le_add_right (hdom i) _)⟩

end Probes

theorem of_radius (hp : 1/2 < p) (hq : p < 1)
    (h : ∀ d : Finset Direction, first ∈ d → second ∈ d → pole ∈ d →
      ∃ (P : Probes d) (r : P.K → ℝ), (∑ k, r k ≤ 1 + bias p) ∧
        (∀ k, |P.L k pole| ≤ r k) ∧ ∀ u k, |P.axial p u k| ≤ r k) :
    OneBit p := by
  classical
  apply of_offers
  intro xs ys
  let g (i : Direction × Bool) := steer hp hq i.1 i.2
  let d := insert first (insert second (insert pole (ys ∪ (xs ×ˢ Finset.univ).image g)))
  have h0 : pole ∈ d := by simp [d]
  obtain ⟨P,r,hr,hz,hu⟩ := h d (by simp [d]) (by simp [d]) h0
  apply P.offers_of_radius hp hq h0 _ _ r hr hz (fun u _ => hu u)
  · intro u h a
    have hj : g (u,a) ∈ (xs ×ˢ Finset.univ).image g :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)))
  · intro v hv
    simp [d,hv]

#print axioms of_radius
end
end N18
