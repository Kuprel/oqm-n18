import N18.Problem
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Projective measurements on the state √p |00⟩ + √(1-p) |11⟩

The qubit parametrization and the proof that projectors are grouped spin
measurements are adapted from Qubit.lean, Measurement.lean and
WernerProjectors.lean. All definitions and proofs are included here. The last
part expands the probabilities for the pure state used in N18.
-/
namespace N18.Quantum
open Matrix
open scoped Kronecker
noncomputable section

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
variable {A : Type} [Fintype A] [DecidableEq A]
structure Projective (P : A → Q) : Prop where
  hermitian : ∀ i, (P i).IsHermitian
  idem : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  complete : ∑ i, P i = 1

def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix that belongs to the point `(x, y, z)`: one half of `1 + x σx + y σy + z σz`. -/
def ρ (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (x:ℂ) • σx + (y:ℂ) • σy + (z:ℂ) • σz)

/-- The four entries of `ρ x y z`, written out. -/
theorem ρ_eq (x y z : ℝ) :
    ρ x y z = !![((1 + z) / 2 : ℂ), ((x - y * Complex.I) / 2 : ℂ);
                 ((x + y * Complex.I) / 2 : ℂ), ((1 - z) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, σx, σy, σz] <;> ring

theorem ρ_isHermitian (x y z : ℝ) : (ρ x y z).IsHermitian := by
  rw [Matrix.IsHermitian, ρ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The matrix of a point has trace one. The chances of all outcomes add up to one. -/
theorem ρ_trace (x y z : ℝ) : (ρ x y z).trace = 1 := by
  rw [ρ_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Different points give different matrices. -/
theorem ρ_injective {x y z x' y' z' : ℝ} (h : ρ x y z = ρ x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rw [ρ_eq, ρ_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [Complex.ext_iff] at h00 h10
  exact ⟨h10.1, h10.2, h00⟩

/-- Every Hermitian 2×2 matrix of trace one is the matrix of exactly one point `(x, y, z)`.
So three real numbers describe the bit, as Step 3 of the page counted. -/
theorem hermitian_trace_one (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (htr : M.trace = 1) : ∃! r : ℝ × ℝ × ℝ, M = ρ r.1 r.2.1 r.2.2 := by
  have h00 : star (M 0 0) = M 0 0 := by
    have := congrFun (congrFun hM 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h11 : star (M 1 1) = M 1 1 := by
    have := congrFun (congrFun hM 1) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h01 : star (M 1 0) = M 0 1 := by
    have := congrFun (congrFun hM 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have htr' : M 0 0 + M 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h00 h11 h01 htr'
  refine ⟨(2 * (M 1 0).re, 2 * (M 1 0).im, (M 0 0).re - (M 1 1).re), ?_, ?_⟩
  · show M = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re)
    rw [ρ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
  · rintro ⟨x, y, z⟩ hxyz
    have hxyz' : M = ρ x y z := hxyz
    have key : ρ x y z = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re) := by
      rw [← hxyz']
      rw [ρ_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
    obtain ⟨hx, hy, hz⟩ := ρ_injective key
    simp [hx, hy, hz]

theorem ρ_pure_iff (x y z : ℝ) :
    ρ x y z * ρ x y z = ρ x y z ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  rw [ρ_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h00
    nlinarith [h00]
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      constructor <;> nlinarith [h]


def spin (u : Direction) (a : Bool) : Q :=
  ρ (sign a * u.x) (sign a * u.y) (sign a * u.z)

theorem spin_sum (u : Direction) : spin u true + spin u false = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, sign, ρ_eq, one_apply] <;> ring

theorem spin_projective (u : Direction) : Projective (spin u) := by
  have h : ∀ a, spin u a * spin u a = spin u a := by
    intro a
    apply (ρ_pure_iff _ _ _).mpr
    cases a <;> simpa [sign] using u.unit
  have e : spin u false = 1 - spin u true := by
    rw [←spin_sum u,add_sub_cancel_left]
  refine ⟨fun _ => ρ_isHermitian _ _ _,h,?_,?_⟩
  · intro a b hab
    cases a <;> cases b <;> first | contradiction | simp [e,Matrix.mul_sub,Matrix.sub_mul,h]
  · simpa [Fintype.sum_bool,add_comm] using spin_sum u

theorem projection_trace (P : Q) (h : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) :
    P.trace = 1 := by
  have eq (i j : Fin 2) : P i 0 * P 0 j + P i 1 * P 1 j = P i j := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun X : Q => X i j) h
  rw [trace_fin_two]
  by_cases h01 : P 0 1 = 0
  · by_cases h10 : P 1 0 = 0
    · have e (i : Fin 2) : P i i = 0 ∨ P i i = 1 := by
        have m : P i i * (P i i - 1) = 0 := by
          have w := eq i i
          rw [mul_sub,mul_one,sub_eq_zero]
          fin_cases i <;> simpa [h01,h10] using w
        exact (mul_eq_zero.mp m).imp_right sub_eq_zero.mp
      rcases e 0 with ha|ha <;> rcases e 1 with hd|hd
      · exact (h0 (by ext a b; fin_cases a <;> fin_cases b <;> simp [ha,hd,h01,h10])).elim
      · simp [ha,hd]
      · simp [ha,hd]
      · exact (h1 (by ext a b; fin_cases a <;> fin_cases b <;> simp [ha,hd,h01,h10,one_apply])).elim
    · apply mul_left_cancel₀ h10
      linear_combination eq 1 0
  · apply mul_left_cancel₀ h01
    linear_combination eq 0 1


theorem spin_exists {P : Q} (hh : P.IsHermitian) (he : P * P = P) (ht : P.trace = 1) :
    ∃ u : Direction, spin u true = P := by
  obtain ⟨⟨x,y,z⟩,rfl,_⟩ := hermitian_trace_one P hh ht
  exact ⟨⟨x,y,z,(ρ_pure_iff x y z).mp he⟩,by simp [spin,sign]⟩

def group (P : Bool → Q) (f : Bool → A) (i : A) : Q :=
  ∑ r, if f r = i then P r else 0

theorem grouping {P : A → Q} (h : Projective P) :
    ∃ (u : Direction) (f : Bool → A), P = group (spin u) f := by
  obtain ⟨i,hi⟩ : ∃ i, P i ≠ 0 := by
    by_contra! hall
    have e := h.complete
    simp [hall] at e
  by_cases hi1 : P i = 1
  · let u : Direction := ⟨1,0,0,by norm_num⟩
    refine ⟨u,fun _ => i,?_⟩
    funext k
    by_cases hik : i = k
    · subst k
      simp [group,hi1,spin_sum]
    · have hk := h.orthogonal i k hik
      rw [hi1,Matrix.one_mul] at hk
      simp [group,hik,hk]
  have ti := projection_trace _ (h.idem i) hi hi1
  obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ P j ≠ 0 := by
    by_contra! hall
    apply hi1
    rw [← h.complete, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ => hall j)]
  have hj1 : P j ≠ 1 := fun e => hi (by simpa [e] using h.orthogonal j i hji)
  have tj := projection_trace _ (h.idem j) hj hj1
  have both : P i + P j = 1 := by
    have idem : (P i + P j) * (P i + P j) = P i + P j := by
      simp only [Matrix.add_mul,Matrix.mul_add,h.idem,h.orthogonal i j hji.symm,
        h.orthogonal j i hji,zero_add,add_zero]
    have t : (P i + P j).trace = 2 := by rw [trace_add,ti,tj]; norm_num
    have nz : P i + P j ≠ 0 := fun e => by simp [e] at t
    by_contra ne
    have e := projection_trace _ idem nz ne
    rw [t] at e
    norm_num at e
  obtain ⟨u,hu⟩ := spin_exists (h.hermitian i) (h.idem i) ti
  have hj' : spin u false = P j := add_left_cancel (show P i + spin u false = P i + P j from
    (by rw [both,← hu,spin_sum]))
  refine ⟨u,fun b => if b then i else j,?_⟩
  funext k
  by_cases hik : i = k
  · subst k
    simp [group,hu,hji]
  by_cases hjk : j = k
  · subst k
    simp [group,hik,hj']
  have zero : P k = 0 := by
    have e := congrArg (fun X : Q => X * P k) both
    simpa [Matrix.add_mul,h.orthogonal i k hik,h.orthogonal j k hjk] using e.symm
  simp [group,hik,hjk,zero]


def amplitude (p : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.sqrt p else Real.sqrt (1-p)

/-- The two nonzero entries of the state vector lie on the diagonal. -/
def joint (p : ℝ) (P R : Q) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    (↑(amplitude p i) : ℂ) * (P ⊗ₖ R) (i,i) (j,j) * ↑(amplitude p j)).re

set_option maxHeartbeats 1200000 in
theorem joint_spin (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    (u v : Direction) (a b : Bool) :
    joint p (spin u a) (spin v b) = born p u v a b := by
  simp [joint, amplitude, spin, ρ_eq, Fin.sum_univ_two, born, correlation]
  have hp' := Real.sq_sqrt hp
  have hq' := Real.sq_sqrt (sub_nonneg.mpr hq)
  ring_nf
  simp only [hp',hq']
  ring

#print axioms N18.Quantum.joint_spin
#print axioms N18.Quantum.grouping
end
end N18.Quantum
