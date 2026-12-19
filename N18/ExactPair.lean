import N18.ExactCost

namespace N18.Quadrature.Exact
noncomputable section
variable {D a b : ℕ}

theorem pair_eq (hD : 0 < D) (ha : a ≤ D) (hb : a ≤ b) (c K S t h z y i : ℕ) :
    (pair D a b c K S t h z y i : ℝ) = (D:ℝ)^5 *
      both (read D a) (read D b) 1 (read D c*read D z) (read D K*read D z)
        (read D t*read D z) (read D S*read D h*read D i*read D y) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hx : (↑(t*z*D^2):ℝ) = (D:ℝ)^4 * (read D t*read D z) := by
    unfold read
    push_cast
    field_simp
  have hy : (↑(S*h*i*y):ℝ) = (D:ℝ)^4 * (read D S*read D h*read D i*read D y) := by
    unfold read
    push_cast
    field_simp
  unfold pair both
  rw [Nat.cast_add,mul_add]
  refine congrArg₂ (· + ·) (cost_eq hD ha hb c K z _ ?_) (cost_eq hD ha hb c K z _ ?_)
  · rw [Nat.cast_add,hx,hy,← mul_add,abs_of_nonneg]
    exact add_nonneg (mul_nonneg (read_nneg _ _) (read_nneg _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg (read_nneg _ _) (read_nneg _ _)) (read_nneg _ _)) (read_nneg _ _))
  · rw [cast_dist,hx,hy,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (D:ℝ)^4)]

#print axioms pair_eq
end
end N18.Quadrature.Exact
