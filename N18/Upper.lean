import N18.Majorant

namespace N18
namespace Radial
open MeasureTheory Set
open scoped Classical
noncomputable section

variable {p : ℝ} (d : Finset Direction)
def weight (k : Pattern d) (f : E → ℝ) :=
  (∫ x, (cell d k).indicator f x) / total pole

theorem weight_total {f : E → ℝ} (hf : Integrable f) :
    ∑ k, weight d k f = (∫ x, f x) / total pole := by
  unfold weight
  rw [← Finset.sum_div,← integral_finsetSum]
  · have e (x : E) : ∑ k, (cell d k).indicator f x = f x := by
      rw [Finset.sum_eq_single_of_mem (pattern d x) (Finset.mem_univ _)]
      · exact indicator_of_mem (show x ∈ cell d (pattern d x) from rfl) _
      · intro j _ hj
        exact indicator_of_notMem (show x ∉ cell d j from Ne.symm hj) _
    simp_rw [e]
  · intro k _
    exact hf.indicator (cell_meas d k)

theorem weight_add (k : Pattern d) {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) :
    weight d k (fun x => f x + g x) = weight d k f + weight d k g := by
  have e (x) : (cell d k).indicator (fun x => f x + g x) x =
      (cell d k).indicator f x + (cell d k).indicator g x := by
    by_cases h : x ∈ cell d k <;> simp [h]
  unfold weight
  simp_rw [e]
  rw [integral_add (hf.indicator (cell_meas d k)) (hg.indicator (cell_meas d k)),add_div]

theorem weight_mul (k : Pattern d) (a : ℝ) (f : E → ℝ) :
    weight d k (fun x => a * f x) = a * weight d k f := by
  have e (x) : (cell d k).indicator (fun x => a * f x) x =
      a * (cell d k).indicator f x := by
    by_cases h : x ∈ cell d k <;> simp [h]
  unfold weight
  simp_rw [e]
  rw [integral_const_mul,mul_div_assoc]

theorem weight_le (k : Pattern d) {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, f x ≤ g x) : weight d k f ≤ weight d k g := by
  apply div_le_div_of_nonneg_right _ (total_pos _).le
  apply integral_mono (hf.indicator (cell_meas d k)) (hg.indicator (cell_meas d k))
  intro x
  by_cases hx : x ∈ cell d k <;> simp [hx,h]

theorem weight_amp (k : Pattern d) (p : ℝ) (u : Direction) :
    weight d k (amp p u) = (toProbes d).axial p u k := by
  have hi : Integrable (fun x => u.x * charge first x + -u.y * charge second x) :=
    ((int_charge first).const_mul u.x).add ((int_charge second).const_mul (-u.y))
  have e : amp p u = fun x => scale p * (u.x * charge first x + -u.y * charge second x) +
      u.z * charge pole x := by funext x; simp [amp,sub_eq_add_neg]
  rw [e,weight_add d k (hi.const_mul _) ((int_charge pole).const_mul _),weight_mul,
    weight_add d k ((int_charge first).const_mul _) ((int_charge second).const_mul _),
    weight_mul,weight_mul, weight_mul]
  simp only [Probes.axial,toProbes,coeff,weight,sub_eq_add_neg,neg_mul]

theorem major_cell (hp : 1/2 < p) (hq : p < 1) (k : Pattern d) (u : Direction) :
    |(toProbes d).axial p u k| ≤ weight d k (major p) := by
  rw [← weight_amp,abs_le]
  refine ⟨?_,weight_le d k (amp_int p u) (major_int p) (amp_le hp hq u)⟩
  have he := weight_le d k ((amp_int p u).const_mul (-1)) (major_int p)
    (fun x => by simpa using (neg_le_abs (amp p u x)).trans (major_bound hp hq u x))
  rw [weight_mul, neg_one_mul] at he
  exact neg_le.mp he

end
end Radial
open Radial

theorem upper {p : ℝ} (hp : 1/2 < p) (hq : p < 1) (h : 8*p + 1 ≤ 11*p^2) :
    OneBit p := by
  classical
  apply of_radius hp hq
  intro d _ _ _
  refine ⟨toProbes d,fun k => weight d k (major p),?_,?_,fun u k => major_cell d hp hq k u⟩
  · exact (weight_total d (major_int p)).trans_le (major_sum hp hq h)
  · intro k
    simpa [Probes.axial,pole] using major_cell d hp hq k pole

#print axioms upper
end N18
