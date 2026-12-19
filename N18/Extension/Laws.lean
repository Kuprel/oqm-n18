import N18.LatitudeMesh
import N18.HingeTest

/-!
# Two independent offers with a change of slope at height one half

With z the absolute height, write R = 1 - 2δ + δz and G = δ(2z - 1)₊.
Use total densities R + cz + 11G and R - cz + G on the two copies.
The second law gets the entire south density and a triangular density on
the north copy. The first law gets the rest, all on the north copy.

These formulas use homogeneous coordinates L and Z = Lz in the radial model.
-/

namespace N18.Extension
open Radial MeasureTheory
open scoped Classical
noncomputable section

def δ : ℝ := 7/500
def base (L Z : ℝ) : ℝ := (1-2*δ)*L + δ*Z
def tip (L Z : ℝ) : ℝ := δ*max (2*Z-L) 0
def denom (c : ℝ) := c+5*δ/2
def slope (c : ℝ) := c+δ+(1-2*δ)^2 / denom c

def baseFn (x : E) := base (lengthMass x) |charge pole x|
def tipFn (x : E) := tip (lengthMass x) |charge pole x|
def crop (c : ℝ) (x : E) :=
  min (slope c * |charge pole x|) (baseFn x + c*|charge pole x|)
def primary (c : ℝ) (x : E) := crop c x + 11*tipFn x
def north (c : ℝ) (x : E) := baseFn x + c*|charge pole x| - crop c x
def south (c : ℝ) (x : E) := baseFn x - c*|charge pole x| + tipFn x

theorem δ_pos : 0 < δ := by norm_num [δ]

theorem base_int : Integrable baseFn :=
  (lengthMass_int.const_mul _).add ((int_charge pole).abs.const_mul _)

theorem tip_int : Integrable tipFn :=
  ((((int_charge pole).abs.const_mul 2).sub lengthMass_int).pos_part).const_mul _

theorem crop_int (c : ℝ) : Integrable (crop c) :=
  ((int_charge pole).abs.const_mul _).inf (base_int.add ((int_charge pole).abs.const_mul c))

theorem primary_int (c : ℝ) : Integrable (primary c) :=
  (crop_int c).add (tip_int.const_mul _)

theorem north_int (c : ℝ) : Integrable (north c) :=
  (base_int.add ((int_charge pole).abs.const_mul _)).sub (crop_int c)

theorem south_int (c : ℝ) : Integrable (south c) :=
  (base_int.sub ((int_charge pole).abs.const_mul _)).add tip_int

variable {c : ℝ}

theorem tip_pos (x : E) : 0 ≤ tipFn x :=
  mul_nonneg δ_pos.le (le_max_right _ _)

theorem slope_large (hc : 0 < c) (hu : c ≤ 3/10) :
    c+δ+2 ≤ slope c := by
  have hd : 0 < denom c := by unfold denom δ; positivity
  unfold slope
  gcongr
  rw [le_div_iff₀ hd]
  unfold denom δ
  linarith

theorem primary_pos (hc : 0 < c) (hu : c ≤ 3/10) (x : E) :
    0 ≤ primary c x := by
  have hz := abs_nonneg (charge pole x)
  have hs : 0 ≤ slope c := by linarith [slope_large hc hu,δ_pos]
  have hl := length_nonneg x
  have hB : 0 ≤ baseFn x := by unfold baseFn base δ; positivity
  exact add_nonneg (le_min (mul_nonneg hs hz) (by positivity))
    (mul_nonneg (by norm_num) (tip_pos x))

theorem north_pos (c : ℝ) (x : E) : 0 ≤ north c x :=
  sub_nonneg.mpr (min_le_right _ _)

theorem south_pos (hu : c ≤ 3/10) (x : E) : 0 ≤ south c x := by
  apply add_nonneg _ (tip_pos x)
  unfold baseFn base δ
  linarith only [abs_charge_le pole x, abs_nonneg (charge pole x),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (charge pole x))]

theorem pole_twins {b : ℝ} (hb : 0 ≤ b) (x : E) :
    twins pole b x = max (|charge pole x| - b*lengthMass x) 0 := by
  rw [twins_at hb,pole_eq,abs_mul,abs_of_nonneg (length_nonneg x),
      mul_max_of_nonneg _ _ (length_nonneg x),mul_zero,mul_sub,mul_comm (lengthMass x) b]

theorem tip_total : ∫ x, tipFn x = δ/2 * total pole := by
  have he (x : E) : tipFn x = (2*δ)*twins pole (1/2) x := by
    rw [pole_twins (by norm_num : (0:ℝ) ≤ 1/2),tipFn,tip,
        show 2*|charge pole x|-lengthMass x =
          2*(|charge pole x|-1/2*lengthMass x) by ring,
        show max (2*(|charge pole x|-1/2*lengthMass x)) 0 =
          2 * max (|charge pole x|-1/2*lengthMass x) 0 by
            rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]]
    ring
  simp_rw [he]
  rw [integral_const_mul,twins_closed (by norm_num) (by norm_num)]
  ring

theorem base_total : ∫ x, baseFn x = (2-3*δ) * total pole := by
  unfold baseFn base
  rw [integral_add (lengthMass_int.const_mul _) ((int_charge pole).abs.const_mul _),
    integral_const_mul,integral_const_mul,meanLength]
  change _ + δ*total pole = _
  ring

/-- The northern residual is a triangle of width denom c / (1 - 2δ). -/
theorem north_total (hc : 0 < c) (hu : c ≤ 3/10) :
    ∫ x, north c x = denom c * total pole := by
  let w := 1-2*δ
  let A := w^2 / denom c
  let b := denom c / w
  have hw : 0 < w := by norm_num [w,δ]
  have hd : 0 < denom c := by unfold denom δ; positivity
  have hA : 0 < A := by unfold A; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1 := by
    rw [show b = denom c / w from rfl,div_le_iff₀ hw]
    unfold denom w δ
    linarith
  have he : A*b=w := by unfold A b; field_simp
  have hf (x : E) : north c x =
      (w*lengthMass x - A*|charge pole x|) + A*twins pole b x := by
    have eq : slope c = c+δ+A := rfl
    rw [north,crop,baseFn,base,eq,pole_twins hb,mul_max_of_nonneg _ _ hA.le,mul_zero,
      mul_sub,← mul_assoc A b,he]
    change w*_+_+_ - min _ (w*_+_+_) = _
    simp only [min_def,max_def]
    split_ifs <;> linarith
  simp_rw [hf]
  erw [integral_add ((lengthMass_int.const_mul w).sub ((int_charge pole).abs.const_mul A))
      ((twins_int pole b).const_mul A),
    integral_sub (lengthMass_int.const_mul _) ((int_charge pole).abs.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,twins_closed hb hb',meanLength]
  change w*(2*total pole)-A*total pole + _ = _
  unfold A b
  field_simp
  ring

theorem south_total (c : ℝ) : ∫ x, south c x = (2-denom c)*total pole := by
  unfold south
  erw [integral_add (base_int.sub ((int_charge pole).abs.const_mul c)) tip_int,
    integral_sub base_int ((int_charge pole).abs.const_mul _),
    integral_const_mul,base_total,tip_total]
  change _ - c*total pole + _ = _
  unfold denom
  ring

theorem primary_total (hc : 0 < c) (hu : c ≤ 3/10) :
    ∫ x, primary c x = 2 * total pole := by
  have he (x : E) : primary c x =
      (baseFn x + c*|charge pole x| - north c x) + 11*tipFn x := by
    unfold primary north
    ring
  simp_rw [he]
  erw [integral_add ((base_int.add ((int_charge pole).abs.const_mul c)).sub
        (north_int c)) (tip_int.const_mul 11),
    integral_sub (base_int.add ((int_charge pole).abs.const_mul _)) (north_int c),
    integral_add base_int ((int_charge pole).abs.const_mul _),integral_const_mul,
    integral_const_mul,base_total,tip_total,north_total hc hu]
  change _ + c*total pole - _ + _ = _
  unfold denom
  ring

end
end N18.Extension
