import N18.Extension.Compensated
import N18.Horizontal

/-!
# Joint convexity and monotonicity for the two longitude signs
-/
namespace N18.Extension
open Quadrature
noncomputable section
variable {a b u v : ℝ}

theorem both_along (hab : a ≤ b) (L H Q W X k : ℝ) :
    Along (fun y => both a b L H Q W X (k*y)) := by
  intro x y u v hu hv he
  have h (z : ℝ) : u*z+v*z=z := by rw [← add_mul,he,one_mul]
  have hh := both_convex hab hu hv L H Q W X (k*x) L H Q W X (k*y)
  rw [h L,h H,h Q,h W,h X,show u*(k*x)+v*(k*y) = k*(u*x+v*y) by ring] at hh
  exact hh

theorem both_mono (hab : a ≤ b) (L H Q W X : ℝ) {Y Y' : ℝ} (hy : 0 ≤ Y) (hy' : Y ≤ Y') :
    both a b L H Q W X Y ≤ both a b L H Q W X Y' := by
  have h := both_along hab L H Q W X 1
  simp only [one_mul] at h
  exact along_mono h (both_even_right _ _ _ _ _ _ _) hy hy'

theorem both_decr (hab : a ≤ b) (L H W X Y : ℝ) {Q Q' : ℝ} (hq : Q ≤ Q') :
    both a b L H Q' W X Y ≤ both a b L H Q W X Y := by
  have h : (b-a)*min Q (L+H) ≤ (b-a)*min Q' (L+H) :=
    mul_le_mul_of_nonneg_left (min_le_min hq le_rfl) (sub_nonneg.mpr hab)
  have h' (T) : fee a b L H Q' W T ≤ fee a b L H Q W T := by
    simp only [fee]
    exact add_le_add le_rfl (max_le_max (sub_le_sub_left h _) le_rfl)
  exact add_le_add (h' _) (h' _)

theorem both_scale {r : ℝ} (hr : 0 ≤ r) (a b L H Q W X Y : ℝ) :
    both a b (r*L) (r*H) (r*Q) (r*W) (r*X) (r*Y) = r*both a b L H Q W X Y := by
  rw [both,both,← mul_add,← mul_sub,fee_scale hr,fee_scale hr,mul_add]

def pairAt (a b z H Q X Y : ℝ) := both a b (base 1 z) H Q (signedTip 1 z) X Y

theorem pair_mix (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1)
    (z H Q X Y z' H' Q' X' Y' l d q x y : ℝ) (hl : l = u*z+v*z') (hd : d = u*H+v*H')
    (hq : u*Q+v*Q' ≤ q) (hx : x = u*X+v*X') (hy : 0 ≤ y) (hy' : y ≤ u*Y+v*Y') :
    pairAt a b l d q x y ≤ u*pairAt a b z H Q X Y + v*pairAt a b z' H' Q' X' Y' := by
  rw [hd,hx]
  unfold pairAt
  refine (both_mono hab _ _ _ _ _ hy hy').trans ((both_decr hab _ _ _ _ _ hq).trans ?_)
  have hL : u*base 1 z + v*base 1 z' = base 1 l := by
    rw [hl]
    unfold base
    linear_combination (1-2*δ)*he
  have hW : u*signedTip 1 z + v*signedTip 1 z' = signedTip 1 l := by
    rw [hl]
    unfold signedTip
    linear_combination -δ*he
  have hh := both_convex hab hu hv (base 1 z) H Q (signedTip 1 z) X Y
    (base 1 z') H' Q' (signedTip 1 z') X' Y'
  rwa [hL,hW] at hh

theorem pair_latitude (hab : a ≤ b) (c K t h : ℝ) (hh : 0 ≤ h) :
    Under (fun z y => pairAt a b z (c*z) (K*z) (t*z) (h*y)) := by
  intro x y x' y' u v r _ _ _ _ hu hv he hr hr'
  refine pair_mix hab hu hv he _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (by ring)
    (le_of_eq (by ring)) (by ring) (mul_nonneg hh hr) ?_
  exact (mul_le_mul_of_nonneg_left hr' hh).trans_eq (by ring)

theorem pair_direction (hab : a ≤ b) (z H Q h : ℝ) (hh : 0 ≤ h) :
    Under (fun t y => pairAt a b z H Q (t*z) (y*h)) := by
  intro x y x' y' u v r _ _ _ _ hu hv he hr hr'
  refine pair_mix hab hu hv he _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [← add_mul,he,one_mul]) (by rw [← add_mul,he,one_mul])
    (by rw [← add_mul,he,one_mul]) (by ring) (mul_nonneg hr hh) ?_
  exact (mul_le_mul_of_nonneg_right hr' hh).trans_eq (by ring)

end
end N18.Extension
