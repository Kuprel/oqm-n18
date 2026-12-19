import N18.Compact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# The separating inequality criterion

A score can use different coefficients for each output pair, including terms
detecting dependence of Bob's marginal on Alice's input. Keeping these terms
is essential since individual deterministic protocols may signal.
-/
namespace N18
open MeasureTheory Set
noncomputable section

variable {ι : Type} [Fintype ι]

def vertex (t : ι → Trial) (ω : Plan) (i : ι) : ℝ :=
  (t i).event.indicator 1 ω

def BellBound (p : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → Trial) (w : ι → ℝ) (L : ℝ),
    (∀ ω : Plan, ∑ i, w i * vertex t ω i ≤ L) →
    ∑ i, w i * (t i).target p ≤ L

theorem vertex_finite (t : ι → Trial) : (range (vertex t)).Finite := by
  classical
  apply (finite_range (fun s : ι → Bool => fun i => if s i then (1:ℝ) else 0)).subset
  rintro _ ⟨ω,rfl⟩
  refine ⟨fun i => decide (ω ∈ (t i).event),?_⟩
  funext i
  by_cases e : ω ∈ (t i).event <;> simp [vertex,e]

theorem BellBound.hull {p : ℝ} (h : BellBound p) (t : ι → Trial) :
    (fun i => (t i).target p) ∈ convexHull ℝ (range (vertex t)) := by
  classical
  by_contra hn
  obtain ⟨f,L,sep,lt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((vertex_finite t).isClosed_convexHull ℝ) hn
  let e (i j : ι) : ℝ := if j = i then 1 else 0
  have decomp (x : ι → ℝ) : (∑ i, f (e i) * x i) = f x := by
    have he : (∑ i, x i • e i) = x := by
      ext j
      simp [Finset.sum_apply,e]
    conv_rhs => rw [← he]
    simp [map_sum,map_smul,mul_comm]
  apply lt.not_ge
  rw [← decomp]
  apply h ι t (fun i => f (e i)) L
  intro ω
  rw [decomp]
  exact (sep _ (subset_convexHull ℝ _ (mem_range_self _))).le

theorem BellBound.finiteMenus {p : ℝ} (h : BellBound p) : FiniteMenus p := by
  classical
  intro s
  obtain ⟨κ,inst,w,z,hw,hn,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp
    (h.hull (fun i : s => i.val))
  choose ω hω using hz
  let μ := Measure.sum (fun k => ENNReal.ofReal (w k) • Measure.dirac (ω k))
  have hm : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k),hn,ENNReal.ofReal_one]
  refine ⟨⟨μ,hm⟩,?_⟩
  intro t ht
  have h' := congrFun he (⟨t,ht⟩ : s)
  rw [Finset.sum_apply] at h'
  refine Eq.trans ?_ h'
  change (μ t.event).toReal = _
  unfold μ
  rw [Measure.sum_apply_of_countable,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [← hω k,Measure.smul_apply,Measure.dirac_apply' _ t.clopen.isOpen.measurableSet]
    by_cases hk : ω k ∈ t.event <;>
      simp [vertex,hk,ENNReal.toReal_ofReal (hw k)]
  · intro k _
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem of_bellBound {p : ℝ} (h : BellBound p) : OneBit p :=
  of_finite_menus h.finiteMenus

theorem OneBit.bellBound {p : ℝ} (h : OneBit p) : BellBound p := by
  classical
  obtain ⟨Ω,m,μ,hm,f,ha,hc,hb,he⟩ := h
  intro ι inst t w L hl
  let S (i : ι) := {ω | f.outcome (t i).u (t i).v ω = ((t i).a,(t i).b)}
  have hs (i : ι) : MeasurableSet (S i) := by
    have hB : Measurable (fun ω => f.bob ω (f.message ω (t i).u) (t i).v) := by
      have h' : Measurable (fun z : Ω × Bool => f.bob z.1 z.2 (t i).v) :=
        measurable_from_prod_countable_left fun b => hb b (t i).v
      exact h'.comp (measurable_id.prodMk (hc (t i).u))
    exact measurableSet_eq_fun ((ha (t i).u).prodMk hB) measurable_const
  let W (i : ι) (ω : Ω) := w i * (S i).indicator (1 : Ω → ℝ) ω
  have hi (i : ι) : Integrable (W i) μ :=
    ((integrable_const (1 : ℝ)).indicator (hs i)).const_mul _
  have hw (i : ι) : w i * (t i).target p = ∫ ω, W i ω ∂μ := by
    unfold W
    rw [integral_const_mul,integral_indicator_one (hs i)]
    exact congrArg (w i * ·) (he _ _ _ _).symm
  simp_rw [hw]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hi' : Integrable (fun ω => ∑ i, W i ω) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine (integral_mono hi' (integrable_const L) ?_).trans (by simp)
  intro ω
  exact hl ((fun u => (f.alice ω u, f.message ω u)),fun z => f.bob ω z.1 z.2)

theorem oneBit_iff_bellBound (p : ℝ) : OneBit p ↔ BellBound p :=
  ⟨OneBit.bellBound,of_bellBound⟩

#print axioms oneBit_iff_bellBound
end
end N18
