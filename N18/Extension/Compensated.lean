import N18.Extension.Test
import N18.DoubleBound

/-!
# A convex integrand after an exact correction

Because both proposals have an upward bend in their density at z = 1/2,
their positive-part cost need not be convex in z. Add (a+11b) times
the tip density before interpolating. Its integral is known exactly.
-/
namespace N18.Extension
open Radial MeasureTheory Quadrature
noncomputable section

def signedTip (L Z : ℝ) := δ*(2*Z-L)
def adjustment (a b : ℝ) := (a+11*b)*δ/4
def adjusted (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  chargeCost p u a b x + (a+11*b)*tipFn x

theorem adjusted_int (p : ℝ) (u : Direction) (a b : ℝ) :
    Integrable (adjusted p u a b) :=
  (chargeCost_int p u a b).add (tip_int.const_mul _)

theorem adjusted_total (p : ℝ) (u : Direction) (a b : ℝ) :
    (∫ x, adjusted p u a b x) =
      2*total pole*(meanCost p u a b+adjustment a b) := by
  unfold adjusted meanCost adjustment
  rw [integral_add (chargeCost_int p u a b) (tip_int.const_mul _),integral_const_mul,tip_total]
  field_simp [(total_pos pole).ne']
  ring

/-- L is the base density, H the pole contribution, Q the uncapped
slope term and W the signed quantity whose positive part is the tip. -/
def fee (a b L H Q W T : ℝ) :=
  let M := max |T| H
  max (M-a*L-(1-a)*H) (max (a*W) 0) +
  max (M-a*L+(1-a)*H-(b-a)*min Q (L+H)) (max (11*b*W) 0)

def both (a b L H Q W X Y : ℝ) :=
  fee a b L H Q W (X+Y) + fee a b L H Q W (X-Y)

theorem fee_at (p : ℝ) (u : Direction) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    adjusted p u a b x = fee a b (baseFn x) (bias p * |charge pole x|)
      (slope (bias p)*|charge pole x|) (signedTip (lengthMass x) |charge pole x|) (amp p u x) := by
  have e (r : ℝ) (hr : 0 ≤ r) :
      max (r*signedTip (lengthMass x) |charge pole x|) 0 = r*tipFn x := by
    unfold tipFn tip signedTip
    rw [mul_max_of_nonneg _ _ δ_pos.le,mul_zero,mul_max_of_nonneg _ _ hr,mul_zero]
  have pair (X Y : ℝ) : max X 0 + Y = max (X+Y) Y := by
    rw [← max_add_add_right,zero_add]
  have he : remainder p u x = max |amp p u x| (bias p*|charge pole x|) -
      bias p*|charge pole x| := by
    rw [remainder,← max_sub_sub_right,sub_self]
  simp only [adjusted,chargeCost,lowerPart,upperPart,topFee,north,south,primary,he,fee,
    e a ha,e (11*b) (by positivity)]
  rw [add_mul a (11*b),add_add_add_comm,pair,pair]
  unfold crop
  congr 2 <;> ring

theorem fee_even (a b L H Q W T : ℝ) : fee a b L H Q W (-T) = fee a b L H Q W T := by
  simp [fee,abs_neg]

theorem both_even_left (a b L H Q W X Y : ℝ) :
    both a b L H Q W (-X) Y = both a b L H Q W X Y := by
  unfold both
  rw [show -X+Y=-(X-Y) by ring,show -X-Y=-(X+Y) by ring,fee_even,fee_even,add_comm]

theorem both_even_right (a b L H Q W X Y : ℝ) :
    both a b L H Q W X (-Y) = both a b L H Q W X Y := by
  unfold both
  rw [sub_neg_eq_add,← sub_eq_add_neg,add_comm]

theorem fee_scale {r : ℝ} (hr : 0 ≤ r) (a b L H Q W T : ℝ) :
    fee a b (r*L) (r*H) (r*Q) (r*W) (r*T) = r*fee a b L H Q W T := by
  simp only [fee,abs_mul,abs_of_nonneg hr]
  have h1 : max (r*|T|) (r*H) = r * max |T| H := (mul_max_of_nonneg _ _ hr).symm
  have h2 : min (r*Q) (r*L+r*H) = r * min Q (L+H) := by
    rw [mul_min_of_nonneg _ _ hr,mul_add]
  rw [h2,mul_add r (max _ _)]
  simp only [mul_max_of_nonneg _ _ hr,mul_zero]
  rw [h1,show a*(r*W) = r*(a*W) by ring,show 11*b*(r*W) = r*(11*b*W) by ring]
  congr 2 <;> ring

variable {a b u v : ℝ}

theorem fee_convex (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (L H Q W T L' H' Q' W' T' : ℝ) :
    fee a b (u*L+v*L') (u*H+v*H') (u*Q+v*Q') (u*W+v*W') (u*T+v*T') ≤
      u*fee a b L H Q W T + v*fee a b L' H' Q' W' T' := by
  have bound (x y x' y' : ℝ) : max (u*x+v*x') (u*y+v*y') ≤
      u*max x y + v*max x' y' :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
  have hw : max |u*T+v*T'| (u*H+v*H') ≤ u*max |T| H + v*max |T'| H' := by
    refine le_trans (max_le_max ?_ le_rfl) (bound _ _ _ _)
    simpa only [abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] using abs_add_le (u*T) (v*T')
  have hh : u*min Q (L+H) + v*min Q' (L'+H') ≤
      min (u*Q+v*Q') (u*L+v*L'+(u*H+v*H')) := by
    refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
       (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)) ?_
    linarith only [mul_le_mul_of_nonneg_left (min_le_right Q (L+H)) hu,
      mul_le_mul_of_nonneg_left (min_le_right Q' (L'+H')) hv]
  have hp (k x x' t : ℝ) (h : t ≤ u*x+v*x') :
      max t (max (k*(u*W+v*W')) 0) ≤
        u * max x (max (k*W) 0) + v * max x' (max (k*W') 0) := by
    have hz := bound (k*W) 0 (k*W') 0
    rw [mul_zero,mul_zero,add_zero,show u*(k*W)+v*(k*W')=k*(u*W+v*W') by ring] at hz
    exact (max_le_max h hz).trans (bound _ _ _ _)
  simp only [fee]
  rw [mul_add u (max _ _), mul_add v (max _ _),add_add_add_comm
    (u * max _ _) (u * max _ _)]
  exact add_le_add (hp _ _ _ _ (by linarith only [hw]))
    (hp _ _ _ _ (by linarith only [hw,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab)]))

theorem both_convex (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (L H Q W X Y L' H' Q' W' X' Y' : ℝ) :
    both a b (u*L+v*L') (u*H+v*H') (u*Q+v*Q') (u*W+v*W') (u*X+v*X') (u*Y+v*Y') ≤
      u*both a b L H Q W X Y + v*both a b L' H' Q' W' X' Y' := by
  unfold both
  rw [show u*X+v*X'+(u*Y+v*Y') = u*(X+Y)+v*(X'+Y') by ring,
    show u*X+v*X'-(u*Y+v*Y') = u*(X-Y)+v*(X'-Y') by ring]
  linarith only [fee_convex hab hu hv L H Q W (X+Y) L' H' Q' W' (X'+Y'),
    fee_convex hab hu hv L H Q W (X-Y) L' H' Q' W' (X'-Y')]

end
end N18.Extension
