import N18.OrbitNodes

/-!
# Certified angle enclosures via half angles and the cosine recurrence
-/
namespace N18.Quadrature.Exact
open Real
noncomputable section

def coeff (n : ℕ) := 2 * cos (2*step n)

theorem coeff_one : coeff 1 = 0 := by
  unfold coeff step
  rw [Nat.cast_one,show 2*(π/(4*1))=π/2 by ring,cos_pi_div_two,mul_zero]

theorem coeff_double {n : ℕ} (hn : 0 < n) :
    0 ≤ coeff (n+n) ∧ coeff (n+n)^2 = 2 + coeff n := by
  have ha : 2*step (n+n) = step n := by
    unfold step
    push_cast
    ring
  have hb := step_bounds hn
  have hc := cos_pos_of_mem_Ioo (x := step n) ⟨by linarith [hb.1,pi_pos],hb.2.1⟩
  rw [coeff,ha,coeff,cos_two_mul]
  exact ⟨by positivity,by ring⟩

def bracket (B n L H : ℕ) :=
  (L:ℝ) ≤ B * coeff n ∧ B * coeff n ≤ (H:ℝ)

theorem start (B : ℕ) : bracket B 1 0 0 := by simp [bracket,coeff_one]

theorem twice {B n L H l h : ℕ} (hn : 0 < n) (hc : bracket B n L H)
    (hl : l^2 ≤ 2*B^2+B*L) (hh : 2*B^2+B*H ≤ h^2) :
    bracket B (n+n) l h := by
  have hl' : (l:ℝ)^2 ≤ 2*(B:ℝ)^2+B*L := by exact_mod_cast hl
  have hh' : 2*(B:ℝ)^2+B*H ≤ (h:ℝ)^2 := by exact_mod_cast hh
  obtain ⟨h0,h1⟩ := coeff_double hn
  have he : ((B:ℝ)*coeff (n+n))^2 = 2*(B:ℝ)^2+B*(B*coeff n) := by
    rw [mul_pow,h1]
    ring
  have ha := mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg (α := ℝ) B)
  have hb := mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α := ℝ) B)
  exact ⟨le_of_sq_le_sq (by linarith only [hl',he,ha]) (by positivity),
    le_of_sq_le_sq (by linarith only [hh',he,hb]) (by positivity)⟩

def ordinate (n i : ℕ) := node n (i-1)

theorem initial {n : ℕ} (hn : 0 < n) : node n 0 = 1 := by
  obtain ⟨hp,hq,-⟩ := step_bounds hn
  have h : 0 < cos (step n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hq⟩
  simp [node,h.ne']

theorem recurrent {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ordinate n (i+2) + ordinate n i = coeff n * ordinate n (i+1) := by
  cases i with
  | succ j =>
    change node n (j+2) + node n j = coeff n * node n (j+1)
    rw [node_next hn,sub_add_cancel,coeff]
  | zero =>
    change node n 1 + node n 0 = 2 * cos (2*step n) * node n 0
    have h : cos (step n-2*step n) = cos (step n) := by
      rw [show step n-2*step n = -step n by ring,cos_neg]
    rw [cos_sub] at h
    simp only [node,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,add_zero,cos_add]
    rw [← add_div,← mul_div_assoc]
    congr 1
    linarith only [h]

#print axioms twice
end
end N18.Quadrature.Exact
