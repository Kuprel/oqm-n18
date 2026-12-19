import N18.Coupled.Slab
import N18.Coupled.Start
import N18.Coupled.Tail

/-! # Joining the knots and the two analytic bounds -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

structure Strand where
  a : ℝ
  b₀ : ℝ
  g₀ : ℝ
  b₁ : ℝ
  g₁ : ℝ
  m : ℝ

def Strand.mix (x : Strand) (l r : ℝ) : Knot :=
  ⟨x.a,l*x.b₀+r*x.b₁,l*x.g₀+r*x.g₁,x.m⟩

def Strand.left (x : Strand) : Knot := ⟨x.a,x.b₀,x.g₀,x.m⟩
def Strand.right (x : Strand) : Knot := ⟨x.a,x.b₁,x.g₁,x.m⟩

def Strand.Joins (x y : Strand) : Prop :=
  x.left.Reaches y.left ∧ x.right.Reaches y.right

def Line.strand (x : Line) : Strand :=
  ⟨read D x.a,read D x.b₀,x.g₀.unit,read D x.b₁,x.g₁.unit,read D x.m⟩

def Slab.initial (q : Slab) : Strand :=
  ⟨0,0.5828*read D q.c₀,-0.14*read D q.c₀,0.5828*read D q.c₁,-0.14*read D q.c₁,0⟩

variable {q : Slab} {p l r : ℝ}

theorem Strand.join {x y : Strand} (hx : x.Joins y)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (he : l+r=1) :
    (x.mix l r).Reaches (y.mix l r) := by
  have h₀ := hx.1
  have h₁ := hx.2
  simp only [Knot.Reaches,left,right] at h₀ h₁
  refine ⟨h₀.1,h₀.2.1,h₀.2.2.1,?_,?_⟩
  · simp only [mix]
    linarith only [mul_le_mul_of_nonneg_left h₀.2.2.2.1 hl,
      mul_le_mul_of_nonneg_left h₁.2.2.2.1 hr,congrArg (fun u => u*(x.m+y.m)^2) he]
  · simp only [mix]
    linarith only [mul_le_mul_of_nonneg_left h₀.2.2.2.2 hl,
      mul_le_mul_of_nonneg_left h₁.2.2.2.2 hr,congrArg (fun u => u*(x.m+y.m)^2) he]

def Through (p l r : ℝ) (x : Strand) : Prop :=
  (x.mix l r).Valid p ∧
    ∀ a v, Range (1/4) a v → a ≤ x.a → ∀ u : Direction,
      ∃ b g, average p u a v b g ≤ (1-a)*(1-b)+v*g

theorem begin_chain (h : q.At p l r) : Through p l r q.initial := by
  have he : q.initial.mix l r = first (bias p) := by
    simp only [Slab.initial,Strand.mix,first,h.eq]
    congr 1 <;> ring
  refine ⟨by rw [he]; exact start h.hp h.hq,?_⟩
  intro a v hv ha u
  have ha' : a = 0 := le_antisymm ha hv.1
  subst a
  have eq := vertical (start h.hp h.hq).1 (start h.hp h.hq).2 hv.2.2.1 hv.2.2.2 u
  simp only [first,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
  exact ⟨_,_,eq⟩

theorem add_line (h : q.At p l r) {x : Strand} (hx : Through p l r x)
    {y : Line} (hy : (y.get l r).Valid p) (hxy : x.Joins y.strand) :
    Through p l r y.strand := by
  refine ⟨hy,?_⟩
  intro a v hv ha u
  rcases le_total a x.a with h'|h'
  · exact hx.2 a v hv h' u
  · exact Knot.segment hx.1 hy (Strand.join hxy h.hl h.hr h.sum) h' ha hv u

theorem finish_chain (h : q.At p l r) (h₀ : 0.2 ≤ bias p) (h₁ : bias p ≤ 1/4)
    {x : Strand} (hx : Through p l r x) (ha : 0.992 ≤ x.a) : OneBit p := by
  refine of_average h.hp h.hq h₀ h₁ ?_
  intro u a v hv
  rcases le_total a x.a with h'|h'
  · exact hx.2 a v hv h' u
  · exact tail h.hp h.hq h₀ h₁ (ha.trans h') hv u

#print axioms finish_chain
end
end N18.Coupled

