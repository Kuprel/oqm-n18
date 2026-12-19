import N18.DoubleBound

/-!
# Integer arithmetic for charging one pair of longitudes

All inputs are natural multiples of the same unit 1/D. Truncated
subtraction computes the positive parts. The two absolute projections
share the same angular term.
-/
namespace N18.Quadrature.Exact
noncomputable section

def read (D n : ℕ) : ℝ := (n:ℝ)/D

def dist (x y : ℕ) := (x-y)+(y-x)
def bigger (x y : ℕ) := x-y+y
def smaller (x y : ℕ) := x-(x-y)

theorem cast_sub (x y : ℕ) : ((x-y:ℕ):ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]

theorem cast_dist (x y : ℕ) : ((dist x y):ℝ) = |(x:ℝ)-y| := by
  rw [dist,Nat.cast_add,cast_sub,cast_sub]
  rcases le_total (x:ℝ) y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem cast_bigger (x y : ℕ) : ((bigger x y):ℝ) = max (x:ℝ) y := by
  rw [bigger,Nat.cast_add,cast_sub]
  rcases le_total (x:ℝ) y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h,zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h,sub_add_cancel]

theorem cast_smaller (x y : ℕ) : ((smaller x y):ℝ) = min (x:ℝ) y := by
  rw [smaller,cast_sub,cast_sub]
  rcases le_total (x:ℝ) y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,max_eq_left (by positivity),min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr h),sub_sub_cancel,max_eq_left (by positivity),min_eq_right h]

def cost (D a b c K z T : ℕ) :=
  let d := c*z
  let m := bigger T (d*D^2) * D
  let e := (D-a)*d*D^2
  let r := a * D^4
  (m - (r+e)) + (m+e - (r + (b-a) * smaller (K*z) (D^2+d) * D^2))

def pair (D a b c K S t h z y i : ℕ) :=
  let X := t*z*D^2
  let Y := S*h*i*y
  cost D a b c K z (X+Y) + cost D a b c K z (dist X Y)

variable {D a b : ℕ}

theorem read_mul (hD : 0 < D) (x) : D * read D x = (x:ℝ) := by
  unfold read
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  field_simp

theorem read_nneg (D x : ℕ) : 0 ≤ read D x := by unfold read; positivity

theorem cost_eq (hD : 0 < D) (ha : a ≤ D) (hb : a ≤ b) (c K z T : ℕ)
    {w : ℝ} (hw : (T:ℝ) = (D:ℝ)^4 * |w|) :
    (cost D a b c K z T : ℝ) = (D:ℝ)^5 *
      fee (read D a) (read D b) 1 (read D c*read D z) (read D K*read D z) w := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hq : (↑D:ℝ)^2+(↑c:ℝ)*↑z = (↑D:ℝ)^2*(1+read D c*read D z) := by
    unfold read
    field_simp
  have hm (r : ℕ) : (r:ℝ)*z = (D:ℝ)^2*(read D r*read D z) := by
    unfold read
    field_simp
  have ht : (↑c:ℝ)*↑z*(↑D:ℝ)^2 = (D:ℝ)^4 * (read D c*read D z) := by
    rw [hm]
    ring
  simp only [cost,Nat.cast_add,cast_sub,Nat.cast_mul,Nat.cast_pow,cast_bigger,cast_smaller,fee]
  rw [hw,ht,← mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^4),hq,hm K,
    ← mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^2),hm c,
    max_eq_left (sub_nonneg.mpr (show (a:ℝ) ≤ D by exact_mod_cast ha)),
    max_eq_left (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hb))]
  rw [← read_mul hD a,← read_mul hD b,mul_add,
    mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^5),
    mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (D:ℝ)^5),mul_zero]
  congr 2 <;> ring

end
end N18.Quadrature.Exact
