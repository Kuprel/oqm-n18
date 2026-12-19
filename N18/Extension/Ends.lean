import N18.Extension.Anchors

namespace N18.Extension
noncomputable section

/-- The starting bound at the left end holds on the whole bias strip. -/
theorem start_at {p l b : ℝ} (hp : 1/2 < p) (hq : p < 1) (hu : bias p ≤ 3/10)
    (hl : l ≤ bias p) (hl' : 0 < l) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h : b*slope l ≤ 2*l) : (Anchor.mk 0 b 0).Valid p := by
  apply start hp hq hu hb
  have hd : 0 < denom l := by unfold denom δ; positivity
  have h₁ := div_le_div_of_nonneg_left (sq_nonneg (1-2*δ)) hd
    (show denom l ≤ denom (bias p) from add_le_add_left hl _)
  unfold slope at *
  linarith only [h,mul_le_mul_of_nonneg_left h₁ hb,
    mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr hl),hl]

theorem end_at {p l : ℝ} {k : Anchor} (hp : 1/2 < p) (hq : p < 1)
    (hu : bias p ≤ 3/10) (hl : l ≤ bias p) (hl' : 6/25 ≤ l) (ha : 9/10 ≤ k.a)
    (h : (1-k.a)*l/2 ≤ l^2/2 - 2*k.a*δ) : k.Enough p := by
  apply Anchor.last hp hq (hl'.trans hl) hu ha
  have he : 1-k.a ≤ bias p + l := by linarith
  linarith only [h,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)]

end
end N18.Extension
