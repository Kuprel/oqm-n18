import N18.TwistBracket

/-!
# A rotational identity with bounded density
A convex combination of two nearby amplitudes cancels the fifth-order component.
-/
namespace N18.Frames
open N18.Radial MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

structure Blend where
  lo : ℝ
  hi : ℝ
  wt : ℝ
  lower : 0 ≤ lo
  order : lo ≤ hi
  upper : hi ≤ 1/2
  prob : wt ∈ Set.Icc (0:ℝ) 1
  balance : wt * residual lo + (1-wt) * residual hi = 0

theorem short_bracket (n : ℕ) : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 4/15 ∧
    residual a ≤ 0 ∧ 0 ≤ residual b ∧ b-a ≤ (1/2:ℝ)^n := by
  induction n with
  | zero =>
      refine ⟨0,4/15,le_rfl,by norm_num,le_rfl,?_,residual_short,by norm_num⟩
      rw [residual_zero]; norm_num
  | succ n ih =>
      obtain ⟨a,b,ha,hab,hb,h1,h2,h3⟩ := ih
      rw [pow_succ]
      rcases le_total (residual ((a+b)/2)) 0 with h|h
      · exact ⟨(a+b)/2,b,by linarith,by linarith,hb,h,h2,by linarith⟩
      · exact ⟨a,(a+b)/2,ha,by linarith,by linarith,h1,h,by linarith⟩

theorem short_blend (n : ℕ) : ∃ d : Blend, d.hi ≤ 4/15 ∧ d.hi - d.lo ≤ (1/2:ℝ)^n := by
  obtain ⟨a,b,h,i,j,h1,h2,h3⟩ := short_bracket n
  rcases h1.eq_or_lt with he|hl
  · exact ⟨⟨a,b,1,h,i,j.trans (by norm_num),⟨by norm_num,le_rfl⟩,by simp [he]⟩,j,h3⟩
  · have h0 : 0 < residual b - residual a := by linarith
    let t := residual b / (residual b - residual a)
    have ht : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg h2 h0.le,div_le_one_of_le₀ (by linarith) h0.le⟩
    refine ⟨⟨a,b,t,h,i,j.trans (by norm_num),ht,?_⟩,j,h3⟩
    have ht' : t * (residual b - residual a) = residual b := div_mul_cancel₀ _ h0.ne'
    linarith

def Blend.normFactor (d : Blend) := d.wt * mass d.lo + (1-d.wt)*mass d.hi

theorem Blend.floor (d : Blend) : 63/128 ≤ d.normFactor := by
  have hl (u : ℝ) : 63/128 ≤ mass u := prof_mean ▸ mass_floor u
  unfold normFactor
  linarith only [mul_le_mul_of_nonneg_left (hl d.lo) d.prob.1,
    mul_le_mul_of_nonneg_left (hl d.hi) (sub_nonneg.mpr d.prob.2)]

theorem Blend.correlation (d : Blend) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    d.wt * avg (twist d.lo) (twist d.lo) x y +
      (1-d.wt) * avg (twist d.hi) (twist d.hi) x y =
      ⟪x,y⟫_ℝ * d.normFactor := by
  rw [mixed_law _ hx hy,mixed_law _ hx hy,normFactor]
  linarith only [congrArg (fun a => (zonal 1 ⟪x,y⟫_ℝ - ⟪x,y⟫_ℝ)*a) d.balance]

#print axioms short_blend
#print axioms Blend.correlation
end
end N18.Frames
