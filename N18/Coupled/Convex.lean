import N18.Coupled.Bill

/-! # Convex interpolation of the corrected integrand -/
namespace N18.Coupled.Bill
open Quadrature
noncomputable section

variable {x y : ℝ}

private theorem control_bound (hx : 0 ≤ x) (hy : 0 ≤ y)
    {M m n C c d U u v : ℝ}
    (h : M ≤ x*m+y*n) (hc : |x*u+y*v-U| ≤ x*c+y*d-C) :
    max (M-U) 0 + C ≤ x*(max (m-u) 0+c) + y*(max (n-v) 0+d) := by
  have hp := (le_abs_self _).trans hc
  have hn := (abs_nonneg _).trans hc
  rw [add_comm _ C, add_max]
  refine max_le ?_ ?_
  · linarith only [h,hp,mul_le_mul_of_nonneg_left (le_max_left (m-u) 0) hx,
      mul_le_mul_of_nonneg_left (le_max_left (n-v) 0) hy]
  · linarith only [hn,mul_le_mul_of_nonneg_left (le_max_right (m-u) 0) hx,
      mul_le_mul_of_nonneg_left (le_max_right (n-v) 0) hy]

theorem fee_mix (hx : 0 ≤ x) (hy : 0 ≤ y) (q r s : Bill) (z u v T T' : ℝ)
    (hc : q.c*z = x*(r.c*u)+y*(s.c*v))
    (hs : |x*r.south 1 u+y*s.south 1 v-q.south 1 z| ≤
      x*penS 1 u+y*penS 1 v-penS 1 z)
    (hn : |x*r.north 1 u+y*s.north 1 v-q.north 1 z| ≤
      x*penN 1 u+y*penN 1 v-penN 1 z) :
    q.fee 1 z (x*T+y*T') ≤ x*r.fee 1 u T + y*s.fee 1 v T' := by
  have h : max |x*T+y*T'| (q.c*z) ≤ x*max |T| (r.c*u)+y*max |T'| (s.c*v) := by
    apply max_le
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hy)
    · rw [hc]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hx)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hy)
  unfold fee penalty
  linarith only [control_bound hx hy h hs,control_bound hx hy h hn]

theorem fee_convex {q : Bill} (hq : q.Bounded) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1)
    (z z' T T' : ℝ) :
    q.fee 1 (x*z+y*z') (x*T+y*T') ≤ x*q.fee 1 z T+y*q.fee 1 z' T' :=
  fee_mix hx hy q q q _ _ _ _ _ (by ring)
    (south_control hq z z' x y hx hy he) (north_control hq z z' x y hx hy he)

theorem both_convex {q : Bill} (hq : q.Bounded) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1)
    (z X Y z' X' Y' : ℝ) :
    q.both 1 (x*z+y*z') (x*X+y*X') (x*Y+y*Y') ≤
      x*q.both 1 z X Y + y*q.both 1 z' X' Y' := by
  unfold both
  rw [show x*X+y*X'+(x*Y+y*Y') = x*(X+Y)+y*(X'+Y') by ring,
      show x*X+y*X'-(x*Y+y*Y') = x*(X-Y)+y*(X'-Y') by ring]
  linarith only [fee_convex hq hx hy he z z' (X+Y) (X'+Y'),
    fee_convex hq hx hy he z z' (X-Y) (X'-Y')]

theorem both_along {q : Bill} (h : q.Bounded) (z X k : ℝ) :
    Along (fun y => q.both 1 z X (k*y)) := by
  intro l r x y hx hy he
  have H := both_convex h hx hy he z X (k*l) z X (k*r)
  rwa [show x*z+y*z=z by rw [← add_mul,he,one_mul],
    show x*X+y*X=X by rw [← add_mul,he,one_mul],
    show x*(k*l)+y*(k*r)=k*(x*l+y*r) by ring] at H

theorem both_mono {q : Bill} (h : q.Bounded) (z X : ℝ) {Y Y' : ℝ} (hy : 0 ≤ Y) (hy' : Y ≤ Y') :
    q.both 1 z X Y ≤ q.both 1 z X Y' := by
  have ho := both_along h z X 1
  simp only [one_mul] at ho
  exact along_mono ho (q.both_even_right 1 z X) hy hy'

theorem both_latitude {q : Bill} (h : q.Bounded) (t : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Under (fun z y => q.both 1 z (t*z) (k*y)) := by
  intro z l z' r x y u _ _ _ _ hx hy he hu hu'
  have H := both_convex h hx hy he z (t*z) (k*l) z' (t*z') (k*r)
  rw [show x*(t*z)+y*(t*z')=t*(x*z+y*z') by ring,
    show x*(k*l)+y*(k*r)=k*(x*l+y*r) by ring] at H
  exact (both_mono h _ _ (mul_nonneg hk hu) (mul_le_mul_of_nonneg_left hu' hk)).trans H

theorem both_direction {q : Bill} (h : q.Bounded) (z : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Under (fun t y => q.both 1 z (t*z) (y*k)) := by
  intro t l t' r x y u _ _ _ _ hx hy he hu hu'
  have H := both_convex h hx hy he z (t*z) (l*k) z (t'*z) (r*k)
  rw [show x*z+y*z=z by rw [← add_mul,he,one_mul],
    show x*(t*z)+y*(t'*z)=(x*t+y*t')*z by ring,
    show x*(l*k)+y*(r*k)=(x*l+y*r)*k by ring] at H
  exact (both_mono h _ _ (mul_nonneg hu hk) (mul_le_mul_of_nonneg_right hu' hk)).trans H

#print axioms both_convex
end
end N18.Coupled.Bill

