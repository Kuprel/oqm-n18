import N18.OrbitSum

namespace N18.Quadrature
open Real Finset
noncomputable section

def step (n : ℕ) := π / (4*n)
def node (n i : ℕ) := cos (step n + i*(2*step n)) / cos (step n)

variable {n : ℕ}

theorem step_bounds (hn : 0 < n) :
    0 < step n ∧ step n < π/2 ∧ ((n+n : ℕ):ℝ)*(2*step n) = π := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  unfold step
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [pi_pos,mul_le_mul_of_nonneg_left h1 pi_pos.le]
  · push_cast
    field_simp
    ring

theorem node_nonneg (hn : 0 < n) (i : ℕ) (hi : i < n) : 0 ≤ node n i := by
  obtain ⟨hp,hq,he⟩ := step_bounds hn
  unfold node
  have hi' : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hi
  push_cast at he
  refine div_nonneg (cos_nonneg_of_mem_Icc ⟨?_,?_⟩)
    (cos_pos_of_mem_Ioo ⟨by linarith,hq⟩).le
  · linarith only [hp,pi_pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le]
  · linarith only [he,hp,mul_le_mul_of_nonneg_right hi' hp.le]

theorem fold_nodes {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (hn : 0 < n) :
    around (n+n) (step n) (fun y => f (cos y / cos (step n))) (step n) =
      2 * ∑ i ∈ range n, f (node n i) := by
  have ht := (step_bounds hn).2.2
  push_cast at ht
  rw [around,sum_range_add,two_mul (∑ i ∈ range n, f (node n i))]
  refine congrArg (fun x : ℝ => (∑ i ∈ range n, f (node n i)) + x) ?_
  rw [← sum_range_reflect (fun i => f (node n i))]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have h : step n + (↑(n + i) : ℝ) * (2 * step n) =
      π - (step n + (↑(n-1-i) : ℝ) * (2 * step n)) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_sub hn,Nat.cast_one]
    linarith only [ht]
  rw [h,cos_pi_sub,neg_div,he]
  rfl

theorem orbit_bound {f : ℝ → ℝ} (hc : Along f)
    (he : ∀ x, f (-x) = f x) (hn : 0 < n) (t : ℝ) :
    (∑ i ∈ range (n+n), f (cos (t+i*(2*step n)))) ≤
      2 * ∑ i ∈ range n, f (node n i) := by
  obtain ⟨hp,hq,ht⟩ := step_bounds hn
  exact (polygon hc he hp hq ht t).trans_eq (fold_nodes he hn)

theorem node_next (hn : 0 < n) (i : ℕ) :
    node n (i+2) = 2*cos (2*step n)*node n (i+1) - node n i := by
  have h : 0 < cos (step n) :=
    cos_pos_of_mem_Ioo ⟨by linarith [(step_bounds hn).1,pi_pos],(step_bounds hn).2.1⟩
  let r := step n + (↑(i+1) : ℝ)*(2*step n)
  have q : step n + (↑(i+2) : ℝ)*(2*step n) = r + 2*step n := by
    unfold r
    push_cast
    ring
  have q' : step n + (i:ℝ)*(2*step n) = r - 2*step n := by
    unfold r
    push_cast
    ring
  unfold node
  rw [q,q',cos_add,cos_sub]
  change _ = 2 * cos _ * (cos r / _) - _
  ring

#print axioms orbit_bound
end
end N18.Quadrature
