import N18.OrbitSum

/-!
# Joint convexity of the upper bound

The arguments are the total density, the pole term, an auxiliary
coefficient in the first draw and a signed projection.
-/
namespace N18.Quadrature
noncomputable section

def fee (a b L D Q T : ℝ) :=
  let M := max |T| D
  max (M-a*L-(1-a)*D) 0 + max (M-a*L+(1-a)*D-(b-a)*min Q (L+D)) 0

def both (a b L D Q X Y : ℝ) :=
  fee a b L D Q (X+Y) + fee a b L D Q (X-Y)

theorem fee_even (a b L D Q T : ℝ) : fee a b L D Q (-T) = fee a b L D Q T := by
  simp [fee,abs_neg]

theorem both_even_left (a b L D Q X Y : ℝ) :
    both a b L D Q (-X) Y = both a b L D Q X Y := by
  unfold both
  rw [show -X+Y=-(X-Y) by ring,show -X-Y=-(X+Y) by ring,fee_even,fee_even,add_comm]

theorem both_even_right (a b L D Q X Y : ℝ) :
    both a b L D Q X (-Y) = both a b L D Q X Y := by
  unfold both
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem fee_scale {r : ℝ} (hr : 0 ≤ r) (a b L D Q T : ℝ) :
    fee a b (r*L) (r*D) (r*Q) (r*T) = r*fee a b L D Q T := by
  simp only [fee,abs_mul,abs_of_nonneg hr]
  have h1 : max (r*|T|) (r*D) = r * max |T| D := (mul_max_of_nonneg _ _ hr).symm
  have h2 : min (r*Q) (r*L+r*D) = r * min Q (L+D) := by
    rw [mul_min_of_nonneg _ _ hr,mul_add]
  rw [h1,h2,mul_add r (max _ _),mul_max_of_nonneg _ 0 hr,mul_max_of_nonneg _ 0 hr,mul_zero]
  congr 2 <;> ring

variable {a b u v : ℝ}

theorem fee_convex (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (L D Q T L' D' Q' T' : ℝ) :
    fee a b (u*L+v*L') (u*D+v*D') (u*Q+v*Q') (u*T+v*T') ≤
      u*fee a b L D Q T + v*fee a b L' D' Q' T' := by
  have bound (x y x' y' : ℝ) : max (u*x+v*x') (u*y+v*y') ≤
      u*max x y + v*max x' y' :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
  have hw : max |u*T+v*T'| (u*D+v*D') ≤ u*max |T| D + v*max |T'| D' := by
    refine le_trans (max_le_max ?_ le_rfl) (bound _ _ _ _)
    simpa only [abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] using abs_add_le (u*T) (v*T')
  have hh : u*min Q (L+D) + v*min Q' (L'+D') ≤
      min (u*Q+v*Q') (u*L+v*L'+(u*D+v*D')) := by
    refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
       (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)) ?_
    linarith only [mul_le_mul_of_nonneg_left (min_le_right Q (L+D)) hu,
      mul_le_mul_of_nonneg_left (min_le_right Q' (L'+D')) hv]
  have hp (x x' t : ℝ) (h : t ≤ u*x+v*x') :
      max t 0 ≤ u * max x 0 + v * max x' 0 := by
    have hz := bound x 0 x' 0
    rw [mul_zero,mul_zero,add_zero] at hz
    exact (max_le_max h le_rfl).trans hz
  simp only [fee]
  rw [mul_add u (max _ _), mul_add v (max _ _),add_add_add_comm
    (u * max _ _) (u * max _ _)]
  exact add_le_add (hp _ _ _ (by linarith only [hw]))
    (hp _ _ _ (by linarith only [hw,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab)]))

theorem both_convex (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (L D Q X Y L' D' Q' X' Y' : ℝ) :
    both a b (u*L+v*L') (u*D+v*D') (u*Q+v*Q') (u*X+v*X') (u*Y+v*Y') ≤
      u*both a b L D Q X Y + v*both a b L' D' Q' X' Y' := by
  unfold both
  rw [show u*X+v*X'+(u*Y+v*Y') = u*(X+Y)+v*(X'+Y') by ring,
    show u*X+v*X'-(u*Y+v*Y') = u*(X-Y)+v*(X'-Y') by ring]
  linarith only [fee_convex hab hu hv L D Q (X+Y) L' D' Q' (X'+Y'),
    fee_convex hab hu hv L D Q (X-Y) L' D' Q' (X'-Y')]

#print axioms both_convex
end
end N18.Quadrature
