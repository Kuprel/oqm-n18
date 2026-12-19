import N18.Quantum
import N18.Dual

/-!
# One protocol for arbitrary finite projective measurements

A setting includes a finite outcome type. This allows different numbers and
names of outcomes on the two sides and at each setting. The proof also covers
a single nonzero projector and any number of zero projectors.
-/

namespace N18.Quantum
noncomputable section
open MeasureTheory Set Matrix
open scoped Kronecker Function

structure Setting where
  Label : Type
  [finite : Fintype Label]
  [decEq : DecidableEq Label]
  operator : Label → Q
  valid : Projective operator

attribute [instance] Setting.finite Setting.decEq

structure Protocol (Ω : Type) where
  alice : Ω → (P : Setting) → P.Label
  message : Ω → Setting → Bool
  bob : Ω → Bool → (R : Setting) → R.Label

/-- One fixed probability law for the seed, independent of both settings. -/
def ProjectiveOneBit (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (F : Protocol Ω),
    (∀ P i, MeasurableSet {ω | F.alice ω P = i}) ∧
    (∀ P, Measurable fun ω => F.message ω P) ∧
    (∀ m R j, MeasurableSet {ω | F.bob ω m R = j}) ∧
    ∀ P R i j, μ.real {ω | F.alice ω P = i ∧ F.bob ω (F.message ω P) R = j} =
      joint p (P.operator i) (R.operator j)

def Setting.axis (P : Setting) := (grouping P.valid).choose
def Setting.readout (P : Setting) : Bool → P.Label :=
  (grouping P.valid).choose_spec.choose
theorem Setting.decode (P : Setting) :
    P.operator = group (spin P.axis) P.readout :=
  (grouping P.valid).choose_spec.choose_spec

theorem joint_sum (p : ℝ) (U V : Bool → Q) :
    joint p (∑ i, U i) (∑ j, V j) =
      ∑ k : Bool × Bool, joint p (U k.1) (V k.2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, joint, add_kronecker, kronecker_add, Matrix.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

theorem joint_group (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (P R : Setting) (i : P.Label) (j : R.Label) :
    joint p (P.operator i) (R.operator j) =
      ∑ k : Bool × Bool, if P.readout k.1 = i ∧ R.readout k.2 = j
        then born p P.axis R.axis k.1 k.2 else 0 := by
  rw [P.decode, R.decode, group, group, joint_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hi : P.readout k.1 = i <;> by_cases hj : R.readout k.2 = j
  · simp [hi,hj,joint_spin p hp hq]
  all_goals simp [hi,hj,joint]

theorem all_projective {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : OneBit p) : ProjectiveOneBit p := by
  obtain ⟨Ω, mΩ, μ, hμ, f, ha, hc, hb, he⟩ := h
  let F : Protocol Ω :=
    ⟨fun ω P => P.readout (f.alice ω P.axis),
     fun ω P => f.message ω P.axis,
     fun ω m R => R.readout (f.bob ω m R.axis)⟩
  refine ⟨Ω, mΩ, μ, hμ, F, ?_, fun P => hc P.axis, ?_, ?_⟩
  · intro P i
    exact (ha P.axis) (show MeasurableSet {a | P.readout a = i} from Set.Finite.measurableSet
      (Set.toFinite _))
  · intro m R j
    exact (hb m R.axis) (show MeasurableSet {b | R.readout b = j} from Set.Finite.measurableSet
      (Set.toFinite _))
  intro P R i j
  let T (k : Bool × Bool) := {ω | f.outcome P.axis R.axis ω = k}
  let S (k : Bool × Bool) :=
    if P.readout k.1 = i ∧ R.readout k.2 = j then T k else ∅
  have ht (k : Bool × Bool) : MeasurableSet (T k) := by
    have hB : Measurable (fun ω => f.bob ω (f.message ω P.axis) R.axis) := by
      have h' : Measurable (fun z : Ω × Bool => f.bob z.1 z.2 R.axis) :=
        measurable_from_prod_countable_left fun b => hb b R.axis
      exact h'.comp (measurable_id.prodMk (hc P.axis))
    exact measurableSet_eq_fun ((ha P.axis).prodMk hB) measurable_const
  have hs (k : Bool × Bool) : MeasurableSet (S k) := by
    unfold S
    split
    · exact ht _
    · exact MeasurableSet.empty
  have ht' (k : Bool × Bool) : S k ⊆ T k := by
    unfold S
    split
    · exact Subset.rfl
    · exact empty_subset _
  have hd : Pairwise (Disjoint on S) := by
    intro a b hne
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    have h₃ : f.outcome P.axis R.axis ω = a := ht' a h₁
    have h₄ : f.outcome P.axis R.axis ω = b := ht' b h₂
    exact hne (h₃.symm.trans h₄)
  have hset : {ω | F.alice ω P = i ∧ F.bob ω (F.message ω P) R = j} = ⋃ k, S k := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro h
      refine ⟨f.outcome P.axis R.axis ω, ?_⟩
      unfold S
      split
      · rfl
      · rename_i hf
        exact absurd h hf
    · rintro ⟨k,h⟩
      unfold S at h
      split at h
      · rename_i g
        have e : f.outcome P.axis R.axis ω = k := h
        rw [← e] at g
        exact g
      · contradiction
  rw [hset, measureReal_iUnion_fintype hd hs, joint_group p hp hq]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold S
  split
  · exact he _ _ _ _
  · simp

def testSpin (u : Direction) : Setting where
  Label := Bool
  operator := spin u
  valid := spin_projective u

theorem of_projective {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h : ProjectiveOneBit p) : OneBit p := by
  obtain ⟨Ω, mΩ, μ, hμ, F, ha, hc, hb, he⟩ := h
  let f : Strategy Ω :=
    ⟨fun ω u => F.alice ω (testSpin u), fun ω u => F.message ω (testSpin u),
     fun ω m v => F.bob ω m (testSpin v)⟩
  refine ⟨Ω, mΩ, μ, hμ, f, ?_, fun u => hc (testSpin u), ?_, ?_⟩
  · intro u
    exact measurable_to_countable' (fun a => ha (testSpin u) a)
  · intro m v
    exact measurable_to_countable' (fun b => hb m (testSpin v) b)
  intro u v a b
  rw [← joint_spin p hp hq]
  have e := he (testSpin u) (testSpin v) a b
  have eq : {ω | f.outcome u v ω = (a,b)} =
      {ω | F.alice ω (testSpin u) = a ∧ F.bob ω (F.message ω (testSpin u)) (testSpin v) = b} := by
    ext ω
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  rw [eq]
  exact e

theorem projective_iff {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    ProjectiveOneBit p ↔ OneBit p :=
  ⟨of_projective hp hq, all_projective hp hq⟩

#print axioms projective_iff
end
end N18.Quantum
