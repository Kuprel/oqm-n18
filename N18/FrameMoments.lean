import N18.Balance
import N18.FifthBound

namespace N18.Frames
open MeasureTheory Set
noncomputable section

theorem signed_sq (z : ℝ) :
    HasDerivAt (fun x : ℝ => x*|x|) (2*|z|) z := by
  have h1 (h : z ≤ 0) : HasDerivAt (fun x : ℝ => -(x*x)) (2*|z|) z := by
    have hd := ((hasDerivAt_id' z).mul (hasDerivAt_id' z)).neg
    rw [abs_of_nonpos h,show 2*(-z) = -(1*z+z*1) by ring]
    exact hd
  have h2 (h : 0 ≤ z) : HasDerivAt (fun x : ℝ => x*x) (2*|z|) z := by
    rw [abs_of_nonneg h,show 2*z=1*z+z*1 by ring]
    exact (hasDerivAt_id' z).mul (hasDerivAt_id' z)
  rcases lt_trichotomy z 0 with h|rfl|h
  · apply (h1 h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    rw [abs_of_neg hx,mul_neg]
  · rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    refine HasDerivWithinAt.union ((h1 le_rfl).hasDerivWithinAt.congr ?_ (by simp))
      ((h2 le_rfl).hasDerivWithinAt.congr ?_ (by simp))
    · intro x hx
      rw [abs_of_nonpos (mem_Iic.mp hx),mul_neg]
    · intro x hx
      rw [abs_of_nonneg (mem_Ici.mp hx)]
  · apply (h2 h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    rw [abs_of_pos hx]

theorem signed_four (z : ℝ) :
    HasDerivAt (fun x : ℝ => (x*|x|)*(x*x)) (4*|z|^3) z := by
  have h := (signed_sq z).mul ((hasDerivAt_id' z).mul (hasDerivAt_id' z))
  rw [show 4*|z|^3 = 2*|z| * (z*z)+z*|z| * (1*z+z*1) by
    rw [pow_succ,sq_abs]
    ring]
  exact h

theorem moment_finite (n : ℕ) : Integrable (fun R => |zed R|^n) uniform :=
  continuous_integrable (zed_cont.abs.pow n)

theorem third_mean : (∫ R, |zed R|^3 ∂uniform) = 1/4 := by
  have hv := balance signed_sq (by fun_prop)
    (C := 2) (fun z h => by rw [abs_mul,abs_abs]; nlinarith [abs_nonneg z])
    (fun z h => by rw [abs_mul,abs_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  have he (z : ℝ) : (1-z^2)*(2*|z|)-2*z*(z*|z|) = 2*|z|-4*|z|^3 := by
    rw [pow_succ |z| 2,sq_abs]
    ring
  simp_rw [he] at hv
  rw [integral_sub ((continuous_integrable zed_cont.abs).const_mul _)
    ((moment_finite _).const_mul _),integral_const_mul,integral_const_mul,abs_mean] at hv
  linarith only [hv]

theorem fifth_mean : (∫ R, |zed R|^5 ∂uniform) = 1/6 := by
  have hv := balance signed_four (by fun_prop) (C := 4)
    (fun z h => by
      simp only [abs_mul,abs_abs]
      nlinarith only [show |z|^4 ≤ 1 by exact pow_le_one₀ (abs_nonneg _) h])
    (fun z h => by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by positivity : 0 ≤ |z|^3)]
      linarith only [show |z|^3 ≤ 1 by exact pow_le_one₀ (abs_nonneg _) h])
  have he (z : ℝ) : (1-z^2)*(4*|z|^3)-2*z*(z*|z| * (z*z)) = 4*|z|^3-6*|z|^5 := by
    rw [show |z|^5=(|z|^2)^2*|z| by ring,pow_succ |z| 2,sq_abs]
    ring
  simp_rw [he] at hv
  rw [integral_sub ((moment_finite _).const_mul _)
    ((moment_finite _).const_mul _),integral_const_mul,integral_const_mul,third_mean] at hv
  linarith only [hv]

theorem prof_mean : (∫ R, |profile (zed R)| ∂uniform) = 63/128 := by
  have he (R : Frame) : |profile (zed R)| =
      (49*|zed R|+70*|zed R|^3 - 63*|zed R|^5)/64 := by
    rw [profile_abs (zed_bound R)]
    unfold profile zonal
    ring
  have ha := (continuous_integrable zed_cont.abs).const_mul (49:ℝ)
  have hb := (moment_finite 3).const_mul (70:ℝ)
  have hc := (moment_finite 5).const_mul (63:ℝ)
  simp_rw [he]
  erw [integral_div,integral_sub (ha.add hb) hc,integral_add ha hb,
    integral_const_mul,integral_const_mul,integral_const_mul,abs_mean,third_mean,fifth_mean]
  norm_num

#print axioms prof_mean
end
end N18.Frames
