import N18.HingeTest
import N18.Projective

/-!
# The maximally entangled endpoint

Use two independent uniform offers. At a cut of mass a the supporting
slope is also a. The integral of the excess is exactly (1-a)^2 by the
spherical cap formula. This gives the endpoint within the same model
of shared randomness as the interval certificates.
-/
namespace N18
open Radial MeasureTheory
open scoped Classical
noncomputable section

namespace BellPair

def axis (u : Direction) : Direction := ⟨u.x,-u.y,u.z,by simpa using u.unit⟩
def conditional (u : Direction) (a : Bool) : Direction :=
  if a then axis u else (axis u).neg

variable (d : Finset Direction)

def mass (u : Direction) (i : (toProbes d).Label × Bool) :=
  (toProbes d).density (conditional u i.2) i.1 / 2

def uniform (i : (toProbes d).Label) := halfWeight d lengthMass i / 2

theorem norm : ∑ i, uniform d i = 1 := by
  unfold uniform
  rw [← Finset.sum_div,halfWeight_sum d lengthMass_int,meanLength,
    mul_div_cancel_right₀ _ (total_pos pole).ne']
  norm_num

theorem prob (u : Direction) (hu : ∀ a, conditional u a ∈ d)
    (v : Direction) (hv : v ∈ d) (a b : Bool) :
    ∑ i, mass d u i * (if (i.2,(toProbes d).response i.1 v) = (a,b) then 1 else 0) =
      born (1/2) u v a b := by
  have he : born (1/2) u v a b = ((1 + sign b * dot (conditional u a) v)/2)/2 := by
    have hs : Real.sqrt (1/2) * Real.sqrt (1-1/2) = 1/2 := by
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num,Real.mul_self_sqrt (by norm_num)]
    cases a <;> simp only [born,correlation,conditional,axis,Direction.neg,dot,sign,
      Bool.false_eq_true,↓reduceIte, mul_assoc 2 (Real.sqrt _) (Real.sqrt _),hs] <;> ring
  rw [he,← (toProbes d).response_prob _ (hu a) v hv b,Fintype.sum_prod_type,
    Finset.sum_comm,Finset.sum_eq_single a]
  · simp [mass,Finset.sum_div,ite_div]
  · intro c _ h
    simp [h]
  · simp

theorem payload_eq (u : Direction) (i : (toProbes d).Label) :
    payload (mass d u) i = |(toProbes d).L i.1 (axis u)|/2 := by
  have hn : (toProbes d).L i.1 (axis u).neg = -(toProbes d).L i.1 (axis u) := by
    rw [(toProbes d).linear _ (axis u).neg,(toProbes d).linear _ (axis u)]
    simp only [Direction.neg]
    ring
  simp only [payload,mass,Probes.density,conditional,Bool.false_eq_true,↓reduceIte,hn,
    ← add_div]
  cases i.2 <;> simp [sign,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem excess (u : Direction) (hu : axis u ∈ d) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    loss (uniform d) (uniform d) (payload (mass d u)) a a ≤ (1-a)*(1-a) := by
  let w := axis u
  have ht : ∫ x, twins w a x = (1-a)^2 * total pole := by
    rcases ha'.eq_or_lt with h|h
    · have he (x : E) : twins w 1 x = 0 := by
        simp only [twins,cap,one_mul,
          max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (abs_charge_le w x))),
          max_eq_right (sub_nonpos.mpr ((le_abs_self _).trans (abs_charge_le w.neg x))),zero_add]
      simp [h,he]
    · exact twins_sum w ha h
  have he (i : (toProbes d).Label) :
      max (payload (mass d u) i - a * uniform d i - a * uniform d i) 0 ≤
        halfWeight d (twins w a) i := by
    have h := weight_le d i.1 ((int_charge w).abs.sub (lengthMass_int.const_mul a))
      (twins_int w a) (twins_bound w a)
    erw [weight_sub d i.1 (int_charge w).abs (lengthMass_int.const_mul a),
      weight_mul,weight_abs d i.1 w hu] at h
    refine max_le ?_ (div_nonneg (weight_nonneg _ _ (twins_pos w a)) (by norm_num))
    rw [payload_eq]
    unfold uniform halfWeight
    dsimp [w] at *
    linarith only [h]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans ?_
  rw [halfWeight_sum d (twins_int w a),ht,mul_div_cancel_right₀ _ (total_pos pole).ne',sq]

end BellPair

open BellPair in
theorem maximally_entangled : OneBit (1/2) := by
  apply of_offers
  intro xs ys
  let g (i : Direction × Bool) := conditional i.1 i.2
  let d := ys ∪ (xs ×ˢ Finset.univ).image g
  have hi (u : Direction) (hu : u ∈ xs) (a : Bool) : conditional u a ∈ d :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem g
      (Finset.mem_product.mpr ⟨hu,Finset.mem_univ a⟩ : (u,a) ∈ xs ×ˢ Finset.univ))
  have hq (i : (toProbes d).Label) : 0 ≤ BellPair.uniform d i :=
    div_nonneg (div_nonneg (weight_nonneg _ _ length_nonneg) (by norm_num)) (by norm_num)
  refine hinge_offers (toProbes d).response (mass d)
    (fun u _ i => div_nonneg ((toProbes d).density_nonneg _ _) (by norm_num))
    ?_ (fun u hu v hv => prob d u (hi u hu) v (Finset.mem_union_left _ hv))
    _ _ hq hq (BellPair.norm d) (BellPair.norm d) ?_
  · intro u hu
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [mass,← Finset.sum_div,fun a => (toProbes d).unit _ (hi u hu a)]
    norm_num
  · intro u hu a ha ha'
    exact ⟨a,excess d u (hi u hu true) ha ha'⟩

theorem maximally_entangled_projective : Quantum.ProjectiveOneBit (1/2) :=
  Quantum.all_projective (by norm_num) (by norm_num) maximally_entangled

#print axioms maximally_entangled_projective
end
end N18
