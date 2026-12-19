import N18.Probes
import N18.Radial

/-!
# From an invariant integral to a finite list

The arrangement of the finitely many hyperplanes partitions the integral
into cells. On each cell every tested projection has constant sign. Thus
integrating the linear functionals within each cell preserves both the
normalizations and the moments exactly.
-/
namespace N18.Radial
open MeasureTheory Set
open scoped RealInnerProductSpace Classical
noncomputable section

variable (d : Finset Direction)
abbrev Pattern := ↥d → Bool
def pattern (x : E) : Pattern d := fun i => side i.1 x
def cell (k : Pattern d) : Set E := {x | pattern d x = k}

theorem cell_meas (k : Pattern d) : MeasurableSet (cell d k) := by
  have e : cell d k = ⋂ i : d, (side i.1) ⁻¹' {k i} := by
    ext x
    simp [cell,pattern,funext_iff]
  rw [e]
  exact MeasurableSet.iInter fun i => side_meas i.1 (measurableSet_singleton _)

def coeff (k : Pattern d) (u : Direction) :=
  (∫ x, (cell d k).indicator (charge u) x) / total pole

def answer (k : Pattern d) (v : Direction) := by
  classical
  exact if h : v ∈ d then k ⟨v,h⟩ else true

theorem ans_eq (k : Pattern d) (v : Direction) (hv : v ∈ d)
    (x : E) (h : x ∈ cell d k) :
    answer d k v = side v x := by
  classical
  change pattern d x = k at h
  rw [← h]
  simp [answer,hv,pattern]

theorem int_cell_charge (k : Pattern d) (u : Direction) :
    Integrable ((cell d k).indicator (charge u)) :=
  (int_charge u).indicator (cell_meas d k)

theorem project_eq (k : Pattern d) (u v : Direction) (hv : v ∈ d) :
    coeff d k u * sign (answer d k v) =
    (∫ x, (cell d k).indicator (product u v) x) / total pole := by
  unfold coeff
  rw [div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ cell d k
  · simp only [indicator_of_mem hx,ans_eq d k v hv x hx]
    rfl
  · simp [hx]

theorem project_self (k : Pattern d) (u : Direction) (hu : u ∈ d) :
    |coeff d k u| = coeff d k u * sign (answer d k u) := by
  have h : 0 ≤ coeff d k u * sign (answer d k u) := by
    rw [project_eq d k u u hu]
    refine div_nonneg (integral_nonneg ?_) (total_pos _).le
    intro x
    apply Set.indicator_nonneg
    intro y _
    rw [product,charge_abs]
    exact abs_nonneg _
  cases e : answer d k u <;> simp [e,sign] at h ⊢ <;> exact h

theorem moment (u v : Direction) (hv : v ∈ d) :
    ∑ k, coeff d k u * sign (answer d k v) = dot u v := by
  simp_rw [fun k => project_eq d k u v hv]
  rw [← Finset.sum_div,← integral_finsetSum]
  · have e (x : E) : ∑ k, (cell d k).indicator (product u v) x = product u v x := by
      classical
      rw [Finset.sum_eq_single_of_mem (pattern d x) (Finset.mem_univ _)]
      · exact indicator_of_mem (show x ∈ cell d (pattern d x) from rfl) _
      · intro j _ hj
        exact indicator_of_notMem (show x ∉ cell d j from Ne.symm hj) _
    simp_rw [e]
    rw [product_eq, total_eq v pole,mul_comm, mul_div_cancel_right₀ _ (total_pos pole).ne']
  · intro k _
    exact (int_product u v).indicator (cell_meas d k)

theorem linear_charge (u : Direction) (x : E) :
    charge u x = u.x * charge first x + u.y * charge second x + u.z * charge pole x := by
  simp [charge,lin,vec,first,second,pole,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem linear_coeff (k : Pattern d) (u : Direction) :
    coeff d k u = u.x * coeff d k first + u.y * coeff d k second + u.z * coeff d k pole := by
  have e (x : E) : (cell d k).indicator (charge u) x =
      u.x * (cell d k).indicator (charge first) x +
      u.y * (cell d k).indicator (charge second) x +
      u.z * (cell d k).indicator (charge pole) x := by
    by_cases h : x ∈ cell d k
    · simpa only [indicator_of_mem h] using linear_charge u x
    · simp [h]
  have hi (v) (a : ℝ) := (int_cell_charge d k v).const_mul a
  unfold coeff
  simp_rw [e]
  have hi2 : Integrable (fun x => u.x * (cell d k).indicator (charge first) x +
      u.y * (cell d k).indicator (charge second) x) :=
    (hi first u.x).add (hi second u.y)
  rw [integral_add hi2 (hi pole u.z),integral_add (hi first u.x) (hi second u.y)]
  simp_rw [integral_const_mul]
  ring

def toProbes : Probes d where
  K := Pattern d
  L := coeff d
  reply := answer d
  linear := linear_coeff d
  norm := by
    intro u h
    simp_rw [fun k => project_self d k u h]
    rw [moment d u u h,dot_self]
  moment := fun u _ v h => moment d u v h

#print axioms toProbes
end
end N18.Radial
