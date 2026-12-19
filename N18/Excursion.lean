import N18.Clip

/-!
# How clipping changes a difference

Reflect the integration variable about the first direction. The two
values of its projection on the difference of the directions have a
sum with the same sign as the first projection.
-/
namespace N18.Radial
open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def cmp (a : ℝ) := (polarity a - polarity (-a))/2

theorem cmp_neg (a : ℝ) : cmp (-a) = -cmp a := by
  rw [cmp,cmp,neg_neg]; ring

theorem cmp_pos {a : ℝ} (h : 0 < a) : cmp a = 1 := by norm_num [cmp,polarity,h.le,h.not_ge]

theorem cmp_mono : Monotone cmp := by
  have hp : Monotone polarity := by
    intro x y h
    unfold polarity
    split_ifs <;> linarith
  intro x y h
  unfold cmp
  linarith only [hp h,hp (neg_le_neg h)]

def excursion (v w : Direction) (b : ℝ) (x : E) :=
  excess v b x * cmp (lin v x - lin w x)

theorem excursion_int (v w : Direction) (b : ℝ) : Integrable (excursion v w b) := by
  have h : Measurable (fun x => lin v x - lin w x) :=
    (continuous_lin v).measurable.sub (continuous_lin w).measurable
  have hi := ((int_pol (excess_int v b) h).sub
    (int_pol (excess_int v b) h.neg)).div_const 2
  convert hi using 1
  funext x
  simp only [excursion,cmp,Pi.sub_apply,Pi.neg_apply]
  ring

theorem excursion_pos (v w : Direction) {b : ℝ} (h : 0 ≤ b) :
    0 ≤ ∫ x, excursion v w b x := by
  let L := (ℝ ∙ vec v).reflection
  have he (x : E) : lin v (L x) = lin v x := by
    rw [show L = (ℝ ∙ vec v).reflection from rfl,reflect_lin,dot_self]
    ring
  have hv (x : E) : excess v b (L x) = excess v b x := by
    simp only [excess,clipped,lengthMass,charge,radial,L.norm_map,he]
  have ht (x : E) : 0 ≤ excursion v w b x + excursion v w b (L x) := by
    simp only [excursion,hv,he,← mul_add]
    have hs : lin w (L x) = 2*lin v x * dot w v - lin w x := reflect_lin v w x
    have hn := sub_nonneg.mpr (dot_bounds w v).2
    rcases le_or_gt 0 (lin v x) with hx|hx
    · refine mul_nonneg ((excess_sign v h x).1 hx) ?_
      have hle : -(lin v x - lin w x) ≤ lin v x - lin w (L x) := by
        linarith only [hs,mul_nonneg hx hn]
      have hc := cmp_mono hle
      rw [cmp_neg] at hc
      linarith
    · refine mul_nonneg_of_nonpos_of_nonpos ((excess_sign v h x).2 hx) ?_
      have hle : lin v x - lin w (L x) ≤ -(lin v x - lin w x) := by
        linarith only [hs,mul_nonpos_of_nonpos_of_nonneg hx.le hn]
      have hc := cmp_mono hle
      rw [cmp_neg] at hc
      linarith
  have hn : 0 ≤ ∫ x, excursion v w b x + excursion v w b (L x) := integral_nonneg ht
  have hi : Integrable (fun x => excursion v w b (L x)) :=
    L.measurePreserving.integrable_comp_of_integrable (excursion_int v w b)
  rw [integral_add (excursion_int v w b) hi, change_var L (excursion v w b)] at hn
  linarith

#print axioms excursion_pos
end
end N18.Radial
