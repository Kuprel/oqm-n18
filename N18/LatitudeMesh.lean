import N18.Polyline
import N18.LatitudeDraw

/-!
# Trapezoid rule for the absolute height

A secant is integrated by the difference of its two cap functions.
The result supplies a bound for every direction on the sphere.
-/
namespace N18.Radial
open MeasureTheory Quadrature
noncomputable section

theorem twins_at {b : ℝ} (hb : 0 ≤ b) (x : E) :
    twins pole b x = lengthMass x * max (|height x| - b) 0 := by
  have h := mul_nonneg hb (length_nonneg x)
  have hn : charge pole.neg x = -charge pole x := by rw [charge,neg_lin,mul_neg,charge]
  have h1 : lengthMass x * |height x| = |charge pole x| := by
    rw [pole_eq,abs_mul,abs_of_nonneg (length_nonneg x)]
  rw [twins,cap,cap,hn,mul_max_of_nonneg _ _ (length_nonneg x),mul_zero,mul_sub,
    h1,mul_comm (lengthMass x) b]
  rcases le_total 0 (charge pole x) with hx|hx
  · rw [abs_of_nonneg hx,max_eq_right
        (show -charge pole x - b*lengthMass x ≤ 0 by linarith),add_zero]
  · rw [abs_of_nonpos hx,max_eq_right
        (show charge pole x - b*lengthMass x ≤ 0 by linarith),zero_add]

theorem twins_closed {b : ℝ} (h : 0 ≤ b) (h' : b ≤ 1) :
    ∫ x, twins pole b x = (1-b)^2 * total pole := by
  rcases h'.eq_or_lt with rfl|h'
  · have h0 (x : E) : twins pole 1 x = 0 := by
      rw [twins_at zero_le_one, max_eq_right (sub_nonpos.mpr (height_bound x)),mul_zero]
    simp [h0]
  · exact twins_sum pole h h'

theorem part_mean {p q : Pt} (hp : 0 ≤ p.z) (hq : q.z ≤ 1) (hl : p.Link q) :
    Integrable (fun x => lengthMass x * part p q |height x|) ∧
      (∫ x, lengthMass x * part p q |height x|) = (2-p.z-q.z) * total pole := by
  have hi := (twins_int pole p.z).sub (twins_int pole q.z)
  have he : (fun x => lengthMass x * part p q |height x|) =
      fun x => (twins pole p.z x - twins pole q.z x) / (q.z-p.z) := by
    ext x
    rw [part,← mul_div_assoc,mul_sub,twins_at hp,twins_at (hp.trans hl.1.le)]
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,integral_sub (twins_int pole p.z) (twins_int pole q.z),
    twins_closed hp (hl.1.le.trans hq),twins_closed (hp.trans hl.1.le) hq,
    div_eq_iff (sub_pos.mpr hl.1).ne']
  ring

theorem changes_mean (F : ℝ → ℝ → ℝ) {p : Pt} {s : List Pt}
    (hp : 0 ≤ p.z) (hc : chain p s) :
    Integrable (fun x => lengthMass x * changes F p s |height x|) ∧
      (∫ x, lengthMass x * changes F p s |height x|) =
        2*(area F p s - (1-p.z)*F p.z p.h)*total pole := by
  induction s generalizing p with
  | nil =>
    simp only [changes,area,mul_zero,show p.z = 1 from hc.1,sub_self,zero_mul]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  | cons q s ih =>
    obtain ⟨hi,he⟩ := part_mean hp (chain_le hc.2) hc.1
    obtain ⟨hi',he'⟩ := ih (hp.trans hc.1.1.le) hc.2
    simp only [changes,mul_add,← mul_assoc]
    refine ⟨(hi.mul_const _).add hi',?_⟩
    erw [integral_add (hi.mul_const _) hi',integral_mul_const,he,he',area]
    ring

theorem latitude_upper (F : ℝ → ℝ → ℝ) (hF : Under F)
    {p : Pt} {s : List Pt} (hp : cover p s) (g : E → ℝ)
    (hg : Integrable g)
    (hb : ∀ x, ∃ y : ℝ, |height x|^2+y^2 ≤ 1 ∧ 0 ≤ y ∧
      g x ≤ lengthMass x * F |height x| y) :
    ∫ x, g x ≤ 2 * total pole * area F p s := by
  obtain ⟨hi,he⟩ := changes_mean F hp.1.ge hp.2
  have ht : (∫ x, g x) ≤ ∫ x, lengthMass x * F p.z p.h +
      lengthMass x * changes F p s |height x| := by
    apply integral_mono hg ((lengthMass_int.mul_const _).add hi)
    intro x
    obtain ⟨y,h1,h2,h3⟩ := hb x
    rw [Pi.add_apply,← mul_add]
    exact h3.trans (mul_le_mul_of_nonneg_left (changes_upper hF hp.2 h1 h2 hp.1.ge
      (hp.1.le.trans (abs_nonneg _))) (length_nonneg x))
  rw [integral_add (lengthMass_int.mul_const _) hi,integral_mul_const,meanLength,he,
    hp.1] at ht
  linarith only [ht]

#print axioms latitude_upper
end
end N18.Radial
