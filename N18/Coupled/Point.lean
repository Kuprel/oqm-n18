import N18.Coupled.Heights

/-! # Domination by two caps on the same axis -/
namespace N18.Coupled
open Radial MeasureTheory
noncomputable section

private theorem shift {p e v j m x y : ℝ} (he : 0 ≤ e) (hv : v ≤ j)
    (hp : p ≤ m+e*v) (h : m ≤ max x y) (hy : y+e*j ≤ 0) :
    max p 0 ≤ max (x+e*v) 0 := by
  apply max_le _ (le_max_right _ _)
  rcases max_choice x y with ha|ha
  · apply le_trans _ (le_max_left _ _)
    linarith
  · apply le_trans _ (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left hv he]

private theorem order_caps {x u v j r : ℝ} (hu : u ≤ j) (hv : v ≤ j) (hw : u+v ≤ j+r) :
    max (x+u) 0 + max (x+v) 0 ≤ max (x+j) 0 + max (x+r) 0 := by
  have h1 := le_max_left (x+j) 0
  have h2 := le_max_left (x+r) 0
  have h3 := le_max_right (x+j) 0
  have h4 := le_max_right (x+r) 0
  rcases max_choice (x+u) 0 with h|h <;>
    rcases max_choice (x+v) 0 with k|k <;> rw [h,k] <;> linarith

theorem tail_point {c e k j r L Z X T : ℝ} (hc : 0.2 ≤ c) (hu : c ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 0.008) (hj : j ≤ 2) (hz : 0 ≤ Z) (hl : Z ≤ L)
    (ht : |T| ≤ L-(1-c^2)*(L-X)-c^2/2*Extension.gap L Z)
    (hcaps : Heights k j r L Z) :
    let R := max (|T|-c*Z) 0
    max (R-(1-e)*S c L Z-k*e*H L Z) 0 +
    max (R+2*c*Z-(1-e)*N c L Z-(1-1.8*e)*Q L Z-0.08*e*F L Z) 0 ≤
    max ((1-c^2)*(X-L)+j*e*L) 0 + max ((1-c^2)*(X-L)+r*e*L) 0 := by
  let M := max |T| (c*Z)
  let A := M-L+0.02*Extension.gap L Z
  have h0 := hz.trans hl
  have hg : 0 ≤ Extension.gap L Z := by
    have hh : max (2*Z-L) 0 ≤ Z := max_le (by linarith) hz
    unfold Extension.gap
    linarith only [hh,hl]
  have hg' : Extension.gap L Z ≤ L := by
    unfold Extension.gap
    linarith only [le_max_right (2*Z-L) 0,hz]
  have hm : A ≤ max ((1-c^2)*(X-L)) (-0.73*L) := by
    have hh : 0.02 ≤ c^2/2 := by nlinarith
    unfold A M
    rcases max_choice |T| (c*Z) with h|h <;> rw [h]
    · apply le_trans _ (le_max_left _ _)
      linarith only [ht,mul_le_mul_of_nonneg_right hh hg]
    · apply le_trans _ (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_right hu hz,hg',hl]
  have hy : -0.73*L+e*(j*L) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj h0) he,
      mul_le_mul_of_nonneg_right he' h0,h0]
  have hR : max (|T|-c*Z) 0 = M - c*Z := by
    unfold M
    simp only [max_def]
    split_ifs <;> linarith
  obtain ⟨hn,hs,_⟩ := cap_heights hz hl
  obtain ⟨hu₁,hu₂,hu₃⟩ := hcaps
  have hh : 0 ≤ 1-125*e := by linarith
  have hS : M-c*Z-(1-e)*S c L Z-k*e*H L Z ≤ A+e*heightS k L Z := by
    have h := mul_nonneg hh hs
    unfold A heightS roomS S at *
    linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hz) he]
  have hN : M-c*Z+2*c*Z-(1-e)*N c L Z-(1-1.8*e)*Q L Z-0.08*e*F L Z ≤
      A+e*heightN L Z := by
    have h := mul_nonneg hh hn
    unfold A heightN roomN N at *
    linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hz) he]
  dsimp only
  rw [hR]
  apply le_trans (add_le_add (shift he hu₂ hS hm hy) (shift he hu₁ hN hm hy))
  apply order_caps
  · linarith only [mul_le_mul_of_nonneg_left hu₂ he]
  · linarith only [mul_le_mul_of_nonneg_left hu₁ he]
  · linarith only [mul_le_mul_of_nonneg_left hu₃ he]

#print axioms tail_point
end
end N18.Coupled
