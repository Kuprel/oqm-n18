import N18.ArcBound

namespace N18.Radial
open Real MeasureTheory
noncomputable section

theorem sandwich_nat {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m n : ℕ, 0 < n ∧ m ≤ n ∧ a < (m:ℝ)/n ∧ (m:ℝ)/n < b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (b-a))
  have hp := sub_pos.mpr hab
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ hp] at hn
  let m := ⌊a*n⌋₊+1
  have hm0 : a*n < (m:ℝ) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one (a*n)
  have hm1 : (m:ℝ) < b*n := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ a*n by positivity),hn]
  have hm : (m:ℝ) ≤ n := hm1.le.trans (mul_le_of_le_one_left hn0.le hb)
  exact ⟨m,n,by exact_mod_cast hn0,by exact_mod_cast hm,(lt_div_iff₀ hn0).mpr hm0,
    (div_lt_iff₀ hn0).mpr hm1⟩

theorem wedge_bound (v w : Direction) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ π)
    (hvw : -1 < dot v w) (hd : cos θ ≤ dot v w) :
    ∫ x, discrepancy v w x ≤ θ / π * (4 * total pole) := by
  have hp := pi_pos
  have hd1 : ∫ x, discrepancy v w x ≤ 4 * total pole := by
    have h := discrepancy_bound v w (n := 1) (m := 1) (by decide) le_rfl hvw (by
      simpa only [Nat.cast_one,div_one,one_mul,cos_pi] using hvw.le)
    simpa using h
  have hn : 0 < 4 * total pole := by have := total_pos pole; positivity
  rw [← div_le_iff₀ hn]
  by_contra! h
  obtain ⟨m,n,h0,h1,h2,h3⟩ := sandwich_nat (by positivity) h
    ((div_le_one hn).mpr hd1)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast h0
  have hs : (m:ℝ)*(π/n) ≤ π := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hp.le).trans_eq (mul_comm _ _)
  have he : θ ≤ m*(π/n) := by
    rw [div_lt_iff₀ hp] at h2
    exact h2.le.trans_eq (by ring)
  have hh := discrepancy_bound v w h0 h1 hvw
    ((cos_le_cos_of_nonneg_of_le_pi hθ hs he).trans hd)
  exact h3.not_ge ((div_le_iff₀ hn).mpr hh)

theorem chord_angle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a ≤ b) (hb' : b ≤ π) : a * sin b ≤ b * sin a := by
  have h0 : 0 ≤ a/b := by positivity
  have h1 : 0 ≤ 1 - a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hs := strictConcaveOn_sin_Icc.concaveOn.2
    (show 0 ∈ Set.Icc (0:ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    (show b ∈ Set.Icc (0:ℝ) π from ⟨hb.le,hb'⟩) h1 h0 (by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,div_mul_cancel₀ _ hb.ne'] at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at hs
  exact hs.trans_eq (mul_comm _ _)

theorem angle_const {a k z : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ π/2) (hz : sin a = z) (hz' : z ≤ 31/50)
    (hk : (z ≤ 29/50 ∧ k = 69/100) ∨ k = 71/100) :
    (2*a) / π ≤ k*z := by
  have hp := pi_pos
  rw [div_le_iff₀ hp]
  rcases hk with ⟨hz1,rfl⟩|rfl
  · have hs : 58/100 ≤ sin (π/5) := by
      have hh := sin_sq_add_cos_sq (π/5)
      rw [cos_pi_div_five] at hh
      have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
      have hu : √5 ≤ 9/4 := by nlinarith
      nlinarith [sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/5 by positivity) (by linarith)]
    have hab : a ≤ π/5 := by
      by_contra! h
      have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ π/5) ha' h
      linarith
    have he := chord_angle ha (by positivity) hab (by linarith)
    rw [hz] at he
    linarith only [he,mul_le_mul_of_nonneg_left hs ha,ha]
  · have hs : 141/200 ≤ sin (π/4) := by
      rw [sin_pi_div_four]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
    have hab : a ≤ π/4 := by
      by_contra! h
      have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ π/4) ha' h
      linarith
    have he := chord_angle ha (by positivity) hab (by linarith)
    rw [hz] at he
    linarith only [he,mul_le_mul_of_nonneg_left hs ha,ha]

#print axioms wedge_bound
#print axioms angle_const
end
end N18.Radial
