import N18.Excursion

namespace N18.Radial
open MeasureTheory
noncomputable section

theorem cmp_apply (f : ℝ → ℝ) (hf : Monotone f) (s t : ℝ) :
    (f s - f t) * cmp (s-t) = |f s - f t| := by
  rcases lt_trichotomy s t with h|h|h
  · rw [← neg_sub t s,cmp_neg,cmp_pos (sub_pos.mpr h),abs_of_nonpos (sub_nonpos.mpr (hf h.le))]
    ring
  · simp [h]
  · rw [cmp_pos (sub_pos.mpr h),mul_one,abs_of_nonneg (sub_nonneg.mpr (hf h.le))]

theorem clip_discrepancy (v w : Direction) (b : ℝ) (x : E) :
    |clipped v b x - clipped w b x| =
      b * discrepancy v w x - excursion v w b x - excursion w v b x := by
  have hp : Monotone polarity := by
    intro a c h
    unfold polarity
    split_ifs <;> linarith
  let f (z : ℝ) := clamp (b * lengthMass x) (radial x * z)
  have hf : Monotone f :=
    fun _ _ h => clamp_mono _ (mul_le_mul_of_nonneg_left h (radial_nonneg _))
  unfold discrepancy excursion excess
  change |f (lin v x) - f (lin w x)| = _
  rw [← cmp_apply f hf,← cmp_apply polarity hp,← neg_sub (lin v x) (lin w x),cmp_neg]
  unfold clipped charge f
  ring

theorem separation_le (v w : Direction) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x, |clipped v b x - clipped w b x| ≤ b * ∫ x, discrepancy v w x := by
  have hi : Integrable (fun x => b * discrepancy v w x - excursion v w b x) :=
    ((discrepancy_int v w).const_mul _).sub (excursion_int v w b)
  simp_rw [clip_discrepancy]
  rw [integral_sub hi (excursion_int w v b),integral_sub
      ((discrepancy_int v w).const_mul _) (excursion_int v w b),integral_const_mul]
  linarith only [excursion_pos v w hb,excursion_pos w v hb]

def sharedClip (v w : Direction) (b : ℝ) (x : E) :=
  (|clipped v b x| + |clipped w b x| - |clipped v b x - clipped w b x|) / 2

theorem sharedClip_int (v w : Direction) (b : ℝ) : Integrable (sharedClip v w b) :=
  ((((clipped_int v b).abs.add (clipped_int w b).abs).sub
    ((clipped_int v b).sub (clipped_int w b)).abs)).div_const 2

theorem sharedClip_total (v w : Direction) {b k : ℝ} (h0 : 0 ≤ b) (h1 : b < 1)
    (hk : ∫ x, discrepancy v w x ≤ (1-k)*(4*total pole)) :
    (2*k*b-b^2)*total pole ≤ ∫ x, sharedClip v w b x := by
  have ha : Integrable (fun x => |clipped v b x| + |clipped w b x|) :=
    (clipped_int v b).abs.add (clipped_int w b).abs
  have hd : Integrable (fun x => |clipped v b x - clipped w b x|) :=
    ((clipped_int v b).sub (clipped_int w b)).abs
  unfold sharedClip
  rw [integral_div,integral_sub ha hd,integral_add (clipped_int v b).abs
    (clipped_int w b).abs,clipped_total v h0 h1,clipped_total w h0 h1]
  linarith only [separation_le v w h0, mul_le_mul_of_nonneg_left hk h0]

#print axioms sharedClip_total
end
end N18.Radial
