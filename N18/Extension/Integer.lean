import N18.Extension.Mixture
import N18.ExactSum

/-!
# Exact integer evaluation of the corrected integrand

All parameters except for the two projections have a common denominator D.
The projection numerator is scaled by D^4 and a single cost by D^5.
Natural subtraction is the positive part of a difference.
-/

namespace N18.Extension
open Quadrature Quadrature.Exact
noncomputable section

def icost (D g a b c K z T : ℕ) :=
  let H := c*z
  let M := bigger T (H*D^2) * D
  let R := (D-2*g)*D+g*z
  let G := g*(2*z-D)
  let shift := (D-a)*H*D^2
  let r := a*R*D^2
  let q := (b-a)*smaller (K*z) (R+H)*D^2
  let f := a*G*D^2
  let j := 11*b*G*D^2
  (M-(r+shift+f)+f) + (M+shift-(r+q+j)+j)

def ipair (D g a b c K S t h z y i : ℕ) :=
  let X := t*z*D^2
  let Y := S*h*i*y
  icost D g a b c K z (X+Y) + icost D g a b c K z (dist X Y)

variable {D g a b : ℕ}

theorem icost_eq (hD : 0 < D) (hg : 2*g ≤ D) (he : read D g = δ)
    (ha : a ≤ D) (hb : a ≤ b) (c K z T : ℕ)
    {w : ℝ} (hw : (T:ℝ) = (D:ℝ)^4 * |w|) :
    (icost D g a b c K z T : ℝ) = (D:ℝ)^5 *
      fee (read D a) (read D b) (base 1 (read D z)) (read D c*read D z) (read D K*read D z)
        (signedTip 1 (read D z)) w := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have gr : (g:ℝ) = D*δ := by rw [← he,read_mul hD]
  have hh (r : ℕ) : (r:ℝ)*z = (D:ℝ)^2*(read D r*read D z) := by
    unfold Exact.read
    field_simp
  have ht : (↑c:ℝ)*↑z*(↑D:ℝ)^2 = (D:ℝ)^4 * (read D c*read D z) := by
    rw [hh]
    ring
  have hr : (↑((D-2*g)*D+g*z:ℕ):ℝ) = (D:ℝ)^2 * base 1 (read D z) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hg]
    push_cast
    rw [gr,← read_mul hD z]
    unfold base
    ring
  have hG : (↑(g*(2*z-D):ℕ):ℝ) = (D:ℝ)^2 * max (signedTip 1 (read D z)) 0 := by
    rw [Nat.cast_mul,cast_sub,Nat.cast_mul,Nat.cast_ofNat,gr,← read_mul hD z,signedTip,
      show 2*((D:ℝ)*read D z)-D = D*(2*read D z-1) by ring,
      show max ((D:ℝ)*(2*read D z-1)) 0 = D * max (2*read D z-1) 0 by
        rw [mul_max_of_nonneg _ _ hd.le,mul_zero],
      show max (δ*(2*read D z-1)) 0 = δ * max (2*read D z-1) 0 by
        rw [mul_max_of_nonneg _ _ δ_pos.le,mul_zero]]
    ring
  have eq (x y v : ℝ) : max (x-(v+y)) 0 + y = max (x-v) y := by
    rw [← sub_sub,← max_add_add_right,sub_add_cancel,zero_add]
  have e (r : ℝ) (hr : 0 ≤ r) :
      max (r*signedTip 1 (read D z)) 0 = r * max (signedTip 1 (read D z)) 0 := by
    rw [mul_max_of_nonneg _ _ hr,mul_zero]
  unfold icost
  dsimp only
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,cast_sub,cast_sub]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,cast_bigger,cast_smaller] at *
  rw [hw,ht,← mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^4),hr,hG,
      hh c,hh K,← mul_add,← mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^2),
      Nat.cast_sub ha,Nat.cast_sub hb,← read_mul hD a,← read_mul hD b]
  simp only [fee,e _ (read_nneg D a),e _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 11) (read_nneg D b))]
  rw [mul_add ((D:ℝ)^5), mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^5),
      mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^5)]
  rw [eq,eq]
  push_cast
  congr 2 <;> ring

theorem pair_eq (hD : 0 < D) (hg : 2*g ≤ D) (he : read D g = δ) (ha : a ≤ D) (hb : a ≤ b) (c K S t h z y i : ℕ) :
    (ipair D g a b c K S t h z y i : ℝ) = (D:ℝ)^5 *
      pairAt (read D a) (read D b) (read D z) (read D c*read D z) (read D K*read D z)
        (read D t*read D z) (read D S*read D h*read D i*read D y) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hx : (↑(t*z*D^2):ℝ) = (D:ℝ)^4 * (read D t*read D z) := by
    unfold Exact.read
    push_cast
    field_simp
  have hy : (↑(S*h*i*y):ℝ) = (D:ℝ)^4 * (read D S*read D h*read D i*read D y) := by
    unfold Exact.read
    push_cast
    field_simp
  unfold ipair pairAt both
  rw [Nat.cast_add,mul_add]
  refine congrArg₂ (· + ·) (icost_eq hD hg he ha hb c K z _ ?_) (icost_eq hD hg he ha hb c K z _ ?_)
  · rw [Nat.cast_add,hx,hy,← mul_add,abs_of_nonneg]
    exact add_nonneg (mul_nonneg (read_nneg _ _) (read_nneg _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg (read_nneg _ _) (read_nneg _ _)) (read_nneg _ _)) (read_nneg _ _))
  · rw [cast_dist,hx,hy,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (D:ℝ)^4)]


end
end N18.Extension
