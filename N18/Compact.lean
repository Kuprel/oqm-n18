import N18.Problem
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# One common seed for every direction

The space of deterministic one-bit response tables is a compact product of
finite spaces. A trial tests one pair of settings and one output pair. The
event of passing a trial is clopen, hence its probability is continuous in
the weak topology. Compactness of probability measures therefore lets us
use different shared random variables on different finite menus.
-/
namespace N18
noncomputable section
open MeasureTheory Set

def Plan := (Direction → Bool × Bool) × (Bool × Direction → Bool)
instance : TopologicalSpace Plan := inferInstanceAs
  (TopologicalSpace ((Direction → Bool × Bool) × (Bool × Direction → Bool)))
instance : CompactSpace Plan := inferInstanceAs
  (CompactSpace ((Direction → Bool × Bool) × (Bool × Direction → Bool)))
instance : T2Space Plan := inferInstanceAs
  (T2Space ((Direction → Bool × Bool) × (Bool × Direction → Bool)))
instance : MeasurableSpace Plan := borel Plan
instance : BorelSpace Plan := ⟨rfl⟩

def lookup : Strategy Plan where
  alice ω u := (ω.1 u).1
  message ω u := (ω.1 u).2
  bob ω m v := ω.2 (m,v)

theorem cont_alice (u : Direction) : Continuous (fun ω => lookup.alice ω u) := by
  unfold lookup
  unfold Plan
  exact ((continuous_apply u).comp continuous_fst).fst

theorem cont_message (u : Direction) : Continuous (fun ω => lookup.message ω u) := by
  unfold lookup
  unfold Plan
  exact ((continuous_apply u).comp continuous_fst).snd

theorem cont_bob (m : Bool) (v : Direction) : Continuous (fun ω => lookup.bob ω m v) := by
  unfold lookup
  unfold Plan
  exact (continuous_apply (m,v)).comp continuous_snd

structure Trial where
  u : Direction
  v : Direction
  a : Bool
  b : Bool

def Trial.event (t : Trial) : Set Plan := {ω | lookup.outcome t.u t.v ω = (t.a,t.b)}
def Trial.target (t : Trial) (p : ℝ) : ℝ := born p t.u t.v t.a t.b

theorem Trial.clopen (t : Trial) : IsClopen t.event := by
  let S (m : Bool) := {ω : Plan | lookup.alice ω t.u = t.a} ∩
    {ω : Plan | lookup.message ω t.u = m} ∩ {ω : Plan | lookup.bob ω m t.v = t.b}
  have h (m : Bool) : IsClopen (S m) :=
    (((isClopen_discrete ({t.a} : Set Bool)).preimage (cont_alice t.u)).inter
     ((isClopen_discrete ({m} : Set Bool)).preimage (cont_message t.u))).inter
     ((isClopen_discrete ({t.b} : Set Bool)).preimage (cont_bob m t.v))
  have he : t.event = S false ∪ S true := by
    ext ω
    cases e : lookup.message ω t.u <;> simp [S, Trial.event, Strategy.outcome, e]
  rw [he]
  exact (h false).union (h true)

theorem Trial.cont (t : Trial) :
    Continuous fun μ : ProbabilityMeasure Plan => (μ : Measure Plan).real t.event := by
  let f : C(Plan, ℝ) := ⟨t.event.indicator 1, t.clopen.continuous_indicator continuous_const⟩
  have e : (fun μ : ProbabilityMeasure Plan => (μ : Measure Plan).real t.event) =
      (fun μ : ProbabilityMeasure Plan => ∫ ω, f ω ∂(μ : Measure Plan)) := by
    funext μ
    exact (integral_indicator_one t.clopen.isOpen.measurableSet).symm
  rw [e]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

def FiniteMenus (p : ℝ) : Prop :=
  ∀ s : Finset Trial, ∃ μ : ProbabilityMeasure Plan,
    ∀ t ∈ s, (μ : Measure Plan).real t.event = t.target p

/-- No compatibility between the solutions on the finite menus is assumed. -/
theorem of_finite_menus {p : ℝ} (h : FiniteMenus p) : OneBit p := by
  let C (t : Trial) := {μ : ProbabilityMeasure Plan | (μ : Measure Plan).real t.event = t.target p}
  have hc (t : Trial) : IsClosed (C t) := isClosed_eq t.cont continuous_const
  have hf (s : Finset Trial) : (univ ∩ ⋂ t ∈ s, C t).Nonempty := by
    obtain ⟨μ,hμ⟩ := h s
    exact ⟨μ,mem_univ _,mem_iInter₂.mpr hμ⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  refine ⟨Plan, inferInstance, μ, μ.property, lookup,
    fun u => (cont_alice u).measurable, fun u => (cont_message u).measurable,
    fun m v => (cont_bob m v).measurable, ?_⟩
  intro u v a b
  exact mem_iInter.mp hμ ⟨u,v,a,b⟩

#print axioms of_finite_menus
end
end N18
