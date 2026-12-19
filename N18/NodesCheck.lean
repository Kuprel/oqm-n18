import N18.CosBounds
import N18.ExactCost

namespace N18.Quadrature.Exact
noncomputable section

def Sandwiched (B n : ℕ) (l h : ℕ → ℕ) (i : ℕ) :=
  (l i:ℝ) ≤ B * ordinate n i ∧ B * ordinate n i ≤ (h i:ℝ)

def feasible (B L H : ℕ) (l h : ℕ → ℕ) (i : ℕ) : Prop :=
  (l (i+2) + h i)*B ≤ L*l (i+1) ∧ H*h (i+1) ≤ (h (i+2)+l i)*B

instance (B L H : ℕ) (l h : ℕ → ℕ) (i : ℕ) : Decidable (feasible B L H l h i) := by
  unfold feasible
  infer_instance

variable {n B L H : ℕ} {l h : ℕ → ℕ}

theorem step_node (hn : 0 < n) (hB : 0 < B) (hc : bracket B n L H)
    {i : ℕ} (hf : feasible B L H l h i)
    (hp : Sandwiched B n l h i) (hq : Sandwiched B n l h (i+1)) :
    Sandwiched B n l h (i+2) := by
  have hd : (0:ℝ) < B := by exact_mod_cast hB
  have he : (B:ℝ) * (B * ordinate n (i+2)) + B*(B*ordinate n i) =
        (B*coeff n)*(B*ordinate n (i+1)) := by
    linear_combination (B:ℝ)^2 * recurrent hn i
  have hfl : ((l (i+2):ℝ) + h i)*B ≤ (L:ℝ)*l (i+1) := by exact_mod_cast hf.1
  have hfh : (H:ℝ)*h (i+1) ≤ ((h (i+2):ℝ)+l i)*B := by exact_mod_cast hf.2
  have h0 := (Nat.cast_nonneg (α := ℝ) _).trans hc.1
  have h1 := (Nat.cast_nonneg (α := ℝ) _).trans hq.1
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith only [he,hfl,mul_le_mul_of_nonneg_left hp.2 hd.le,
      mul_le_mul hc.1 hq.1 (by positivity) h0]
  · apply le_of_mul_le_mul_left _ hd
    linarith only [he,hfh,mul_le_mul_of_nonneg_left hp.1 hd.le,
      mul_le_mul hc.2 hq.2 h1 (by positivity)]

theorem nodes_checked {D : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hB : 0 < B) (hD : 0 < D) (hc : bracket B n L H)
    (hzero : l 0 = B ∧ h 0 = B ∧ l 1 = B ∧ h 1 = B)
    -- To enclose ordinates 0 through n the last recurrence starts at n - 2.
    (hf : ∀ i : Fin (n-1), feasible B L H l h i.val)
    (hy : ∀ i : Fin n, h (i.val+1)*D ≤ Y i.val*B) :
    ∀ i < n, node n i ≤ read D (Y i) := by
  have hs (j : ℕ) (hj : j ≤ n) : Sandwiched B n l h j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [Sandwiched,ordinate,initial hn,hzero.1,hzero.2.1]
    | one => simp [Sandwiched,ordinate,initial hn,hzero.2.2.1,hzero.2.2.2]
    | more i ih ih' => exact step_node hn hB hc (hf ⟨i,by omega⟩) (ih (by omega)) (ih' (by omega))
  intro i hi
  have hw : (B:ℝ)*node n i ≤ h (i+1) := (hs (i+1) hi).2
  have he : (h (i+1):ℝ)*D ≤ (Y i:ℝ)*B := by exact_mod_cast hy ⟨i,hi⟩
  rw [read,le_div_iff₀ (show (0:ℝ) < D by exact_mod_cast hD)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < B by exact_mod_cast hB)
  linarith only [he,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) D)]

#print axioms nodes_checked
end
end N18.Quadrature.Exact
