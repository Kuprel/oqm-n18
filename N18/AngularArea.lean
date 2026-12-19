import N18.SweepBound
import N18.Knots

namespace N18.Quadrature
noncomputable section

theorem area_line (F G : ℝ → ℝ → ℝ) (u v : ℝ) (p : Pt) (s : List Pt) :
    area (fun z h => u*F z h + v*G z h) p s = u*area F p s + v*area G p s := by
  induction s generalizing p with
  | nil => simp [area]
  | cons q s ih =>
    simp only [area,ih]
    ring

theorem area_mono {p : Pt} {s : List Pt} (hp : chain p s) (hz : 0 ≤ p.z)
    {F G : ℝ → ℝ → ℝ} (h : ∀ z h, 0 ≤ z → 0 ≤ h → F z h ≤ G z h) :
    area F p s ≤ area G p s := by
  induction s generalizing p with
  | nil => exact le_rfl
  | cons q s ih =>
    have hq := hz.trans hp.1.1.le
    simp only [area]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num)) (ih hp.2 hq)
    exact mul_le_mul_of_nonneg_left (add_le_add (h _ _ hz hp.1.2.1)
      (h _ _ hq hp.1.2.2.1)) (sub_nonneg.mpr hp.1.1.le)

theorem area_mix {p : Pt} {s : List Pt} (hp : cover p s)
    {F G H : ℝ → ℝ → ℝ} {u v : ℝ}
    (h : ∀ z y, 0 ≤ z → 0 ≤ y → F z y ≤ u*G z y + v*H z y) :
    area F p s ≤ u*area G p s + v*area H p s := by
  rw [← area_line]
  exact area_mono hp.2 hp.1.ge h

def estimate (g : Grid) (q : Pt) (s : List Pt) (a b c K S t h : ℝ) :=
  area (row g a b c K S t h) q s

theorem under_estimate (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    {a b S : ℝ} (hab : a ≤ b) (c K : ℝ) (hS : 0 ≤ S) :
    Under (estimate g q s a b c K S) := by
  intro x y x' y' u v t hx hx' hy hy' hu hv he ht ht'
  exact area_mix hq fun z r _ hr => row_direction g hab c K z hS hr
    x y x' y' u v t hx hx' hy hy' hu hv he ht ht'

end
end N18.Quadrature

namespace N18.Radial
open Quadrature
noncomputable section

theorem balance_upper (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    (p : ℝ) (u : Direction) {a b h : ℝ} (hab : a ≤ b)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) :
    2*g.n * balance p u a b ≤
      estimate g q s a b (bias p) (bias p+1/bias p) (scale p) |u.z| h := by
  let F := row g a b (bias p) (bias p+1/bias p) (scale p) |u.z| h
  have hf : Under F := row_under g hab _ _ _ (scale_nonneg p) hh
  have he : Under (fun z y => 2*F z y) := by simpa only [two_mul] using hf.add hf
  have hl := latitude_upper _ he hq _ (sweep_int p u a b g.n) (sweep_upper g p u hab hh hu)
  have ha : area (fun z y => 2*F z y) q s = 2 * area F q s := by
    simpa using area_line F F 2 0 q s
  rw [sweep_mean,ha] at hl
  change 2*g.n * ((∫ x, bill p u a b x)/(2*total pole)) ≤ area F q s
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (total_pos pole))]
  linarith only [hl]

#print axioms balance_upper
end
end N18.Radial
