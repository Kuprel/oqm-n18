import N18.Tariff
import N18.Polyline

namespace N18.Quadrature
noncomputable section
variable {a b u v : ℝ}

theorem both_along (hab : a ≤ b) (L D Q X k : ℝ) :
    Along (fun y => both a b L D Q X (k*y)) := by
  intro x y u v hu hv he
  have h (z : ℝ) : u*z+v*z=z := by rw [← add_mul,he,one_mul]
  have hh := both_convex hab hu hv L D Q X (k*x) L D Q X (k*y)
  rw [h L,h D,h Q,h X,show u*(k*x)+v*(k*y) = k*(u*x+v*y) by ring] at hh
  exact hh

theorem along_mono {f : ℝ → ℝ} (h : Along f) (he : ∀ x, f (-x)=f x)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : f x ≤ f y := by
  rcases (hx.trans hy).eq_or_lt with h0|h0
  · rw [le_antisymm hy (h0.ge.trans hx)]
  have h' := h.contract he (show -1 ≤ x / y by
    linarith only [div_nonneg hx h0.le]) ((div_le_one h0).mpr hy) y
  rw [div_mul_cancel₀ _ h0.ne'] at h'
  exact h'

theorem both_mono (hab : a ≤ b) (L D Q X : ℝ) {Y Y' : ℝ} (hy : 0 ≤ Y) (hy' : Y ≤ Y') :
    both a b L D Q X Y ≤ both a b L D Q X Y' := by
  have h := both_along hab L D Q X 1
  simp only [one_mul] at h
  exact along_mono h (both_even_right _ _ _ _ _ _) hy hy'

theorem both_decr (hab : a ≤ b) (L D X Y : ℝ) {Q Q' : ℝ} (hq : Q ≤ Q') :
    both a b L D Q' X Y ≤ both a b L D Q X Y := by
  have h : (b-a)*min Q (L+D) ≤ (b-a)*min Q' (L+D) :=
    mul_le_mul_of_nonneg_left (min_le_min hq le_rfl) (sub_nonneg.mpr hab)
  have h' (T) : fee a b L D Q' T ≤ fee a b L D Q T := by
    simp only [fee]
    exact add_le_add le_rfl (max_le_max (sub_le_sub_left h _) le_rfl)
  exact add_le_add (h' _) (h' _)

theorem both_scale {r : ℝ} (hr : 0 ≤ r) (a b L D Q X Y : ℝ) :
    both a b (r*L) (r*D) (r*Q) (r*X) (r*Y) = r*both a b L D Q X Y := by
  rw [both,both,← mul_add,← mul_sub,fee_scale hr,fee_scale hr,mul_add]

theorem both_mix (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1)
    (D Q X Y D' Q' X' Y' d q x y : ℝ) (hd : d = u*D+v*D')
    (hq : u*Q+v*Q' ≤ q) (hx : x = u*X+v*X') (hy : 0 ≤ y) (hy' : y ≤ u*Y+v*Y') :
    both a b 1 d q x y ≤ u*both a b 1 D Q X Y + v*both a b 1 D' Q' X' Y' := by
  rw [hd,hx]
  refine (both_mono hab _ _ _ _ hy hy').trans ((both_decr hab _ _ _ _ hq).trans ?_)
  have hh := both_convex hab hu hv 1 D Q X Y 1 D' Q' X' Y'
  rwa [mul_one,mul_one,he] at hh

theorem both_latitude (hab : a ≤ b) (c K t h : ℝ) (hh : 0 ≤ h) :
    Under (fun z y => both a b 1 (c*z) (K*z) (t*z) (h*y)) := by
  intro x y x' y' u v r _ _ _ _ hu hv he hr hr'
  refine both_mix hab hu hv he _ _ _ _ _ _ _ _ _ _ _ _ (by ring)
    (le_of_eq (by ring)) (by ring) (mul_nonneg hh hr) ?_
  exact (mul_le_mul_of_nonneg_left hr' hh).trans_eq (by ring)

theorem both_direction (hab : a ≤ b) (D Q z h : ℝ) (hh : 0 ≤ h) :
    Under (fun t y => both a b 1 D Q (t*z) (y*h)) := by
  intro x y x' y' u v r _ _ _ _ hu hv he hr hr'
  refine both_mix hab hu hv he _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [← add_mul,he,one_mul]) (by rw [← add_mul,he,one_mul])
      (by ring) (mul_nonneg hr hh) ?_
  exact (mul_le_mul_of_nonneg_right hr' hh).trans_eq (by ring)

#print axioms both_mix
end
end N18.Quadrature
