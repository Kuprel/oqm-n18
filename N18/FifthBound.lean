import N18.Quintic
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for an angular weight
-/
namespace N18.Frames
noncomputable section

def profile (z : ℝ) := z - zonal 1 z / 8

theorem profile_odd (z : ℝ) : profile (-z) = -profile z := by
  unfold profile zonal
  ring

theorem profile_nonneg {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) : 0 ≤ profile z := by
  have h2 : 0 ≤ 1-z^2 := by nlinarith
  unfold profile zonal
  linarith only [h,mul_nonneg (show 0 ≤ z^3 by positivity) h2,show 0 ≤ z^3 by positivity]

theorem profile_abs {z : ℝ} (h : |z| ≤ 1) : |profile z| = profile |z| := by
  have h0 := profile_nonneg (abs_nonneg z) h
  rcases le_total 0 z with hp|hp
  · rw [abs_of_nonneg hp] at h0 ⊢
    exact abs_of_nonneg h0
  · rw [abs_of_nonpos hp,profile_odd] at h0 ⊢
    exact abs_of_nonpos (neg_nonneg.mp h0)

theorem prof_bound {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) :
    profile z + (1-z^2)^2 * (5-4*z^2)/8 ≤ 183/200 := by
  rw [← sub_nonneg]
  rcases le_total z (9/10) with h1|h1
  · let a := 9 - 10*z
    let b := 10*z
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; positivity
    have he : 183/200 - (profile z + (1-z^2)^2 * (5-4*z^2)/8) =
        (464*a^6 + 3363/2*a^5*b + 7431/2*a^4*b^2 + 24205/4*a^3*b^3 +
         400989/100*a^2*b^4 + 138207/4000*a*b^5 + 61291/20000*b^6)/(1600*9^6) := by
      unfold profile zonal a b
      ring
    rw [he]
    positivity
  · let a := 10-10*z
    let b := 10*z-9
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have he : 183/200 - (profile z + (1-z^2)^2 * (5-4*z^2)/8) =
        (61291/20000*a^6 + 13273/800*a^5*b + 33971/400*a^4*b^2 + 1242/5*a^3*b^3 +
         357*a^2*b^4 + 244*a*b^5 + 64*b^6)/1600 := by
      unfold profile zonal a b
      ring
    rw [he]
    positivity

theorem fifth_sq (x y : ℝ) : fifth x y ^ 2 + fifth y x ^ 2 = (x^2+y^2)^5 := by
  unfold fifth
  ring

theorem fifth_le (x y : ℝ) :
    |fifth x y| ≤ (x^2+y^2)^2 * (1/4 + (x^2+y^2)) := by
  have hn : 0 ≤ x^2+y^2 := by positivity
  have hg : 0 ≤ (x^2+y^2)^4 * (x^2+y^2-1/4)^2 := by positivity
  have hu : (fifth x y)^2 ≤ ((x^2+y^2)^2 * (1/4 + (x^2+y^2)))^2 := by
    linarith only [fifth_sq x y,sq_nonneg (fifth y x),hg]
  exact abs_le_of_sq_le_sq hu (by positivity)

theorem profile_fifth_bound {x y z a : ℝ} (hu : x^2+y^2+z^2=1) (ha : |a| ≤ 1/2) :
    |profile z + a*fifth x y| ≤ 183/200 := by
  have hz : |z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,profile_abs hz]
  have hlt := mul_le_mul ha (fifth_le x y) (abs_nonneg _) (by norm_num)
  have he := prof_bound (abs_nonneg z) hz
  rw [sq_abs] at he
  rw [show x^2+y^2=1-z^2 by linarith] at hlt
  linarith only [hlt,he]

#print axioms profile_fifth_bound
end
end N18.Frames
