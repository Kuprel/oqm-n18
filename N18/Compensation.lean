import N18.Room

/-!
# Allocating mass to both sides of a cut

The positive term clips projections at a multiple of the first proposal's
mass on the cut. We subtract two caps at a level depending on its complement.
The two integrated losses add up to a constant independent of the cut.
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p a k η : ℝ}

def twins (w : Direction) (b : ℝ) (x : E) := cap w b x + cap w.neg b x

theorem twins_int (w : Direction) (b : ℝ) : Integrable (twins w b) :=
  (cap_int w b).add (cap_int w.neg b)

theorem twins_sum (w : Direction) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    ∫ x, twins w b x = (1-b)^2 * total pole := by
  unfold twins
  rw [integral_add (cap_int w b) (cap_int w.neg b),cap_total w hb hb',cap_total w.neg hb hb']
  ring

theorem twins_pos (w : Direction) (b : ℝ) (x : E) : 0 ≤ twins w b x :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem twins_bound (w : Direction) (b : ℝ) (x : E) :
    |charge w x| - b * lengthMass x ≤ twins w b x := by
  have hn : charge w.neg x = -charge w x := by rw [charge,neg_lin,mul_neg,charge]
  rw [twins,cap,cap,hn]
  rcases le_total 0 (charge w x) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_of_le (le_max_right _ _) (le_max_left _ _)

def common (v v' w : Direction) (a k η : ℝ) (x : E) :=
  (η/a) * sharedClip v v' (a*k) x - (η/(1-a)) * twins w (1-(1-a)*k) x

theorem common_int (v v' w : Direction) (a k η : ℝ) : Integrable (common v v' w a k η) :=
  ((sharedClip_int v v' _).const_mul _).sub ((twins_int w _).const_mul _)

theorem common_sum (v v' w : Direction)
    (ha : 0 < a) (ha' : a < 1) (hk : 0 < k) (hk' : k ≤ 1) (hη : 0 ≤ η)
    (he : ∫ x, discrepancy v v' x ≤ (1-k)*(4*total pole)) :
    k^2 * η ≤ (∫ x, common v v' w a k η x) / total pole := by
  have hb := sub_pos.mpr ha'
  have hb' : 1-a < 1 := by linarith
  have hj : 0 ≤ 1-(1-a)*k := sub_nonneg.mpr
    ((mul_le_of_le_one_right hb.le hk').trans hb'.le)
  have hj' : 1-(1-a)*k < 1 := sub_lt_self _ (mul_pos hb hk)
  have hd := sharedClip_total v v' (mul_pos ha hk).le
    ((mul_le_of_le_one_right ha.le hk').trans_lt ha') he
  rw [le_div_iff₀ (total_pos pole)]
  unfold common
  rw [integral_sub ((sharedClip_int v v' _).const_mul _) ((twins_int w _).const_mul _),
    integral_const_mul,integral_const_mul,twins_sum w hj hj']
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hd (div_nonneg hη ha.le)) le_rfl)
  apply le_of_eq
  field_simp
  ring

theorem common_le (v v' w : Direction) (x : E) (ha : 0 < a) (ha' : a < 1)
    (hk : 0 < k) (hη : 0 ≤ η) :
    a * common v v' w a k η x ≤ η * sharedClip v v' (a*k) x ∧
    (1-a) * common v v' w a k η x ≤ η * (lengthMass x - |charge w x|) := by
  have hb := sub_pos.mpr ha'
  unfold common
  constructor
  · rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ha.ne']
    exact sub_le_self _ (mul_nonneg ha.le (mul_nonneg (div_nonneg hη hb.le) (twins_pos _ _ _)))
  · rw [mul_sub,← mul_assoc (1-a) (η/(1-a)),mul_div_cancel₀ _ hb.ne']
    have hh := mul_le_mul_of_nonneg_left (shared_limit v v' (mul_pos ha hk).le x)
      (div_nonneg hη ha.le)
    rw [show η/a*(a*k*lengthMass x) = η*k*lengthMass x by field_simp] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hb.le,
      mul_le_mul_of_nonneg_left (twins_bound w (1-(1-a)*k) x) hη]

theorem common_exists (hp : 1/2 < p) (hq : p < 1) (h : 1/2 ≤ bias p)
    (h' : bias p ≤ 31/50) (u : Direction) (ha : 0 < a) (ha' : a < 1) :
    ∃ g : E → ℝ, Integrable g ∧ rate (bias p) ≤ (∫ x, g x)/total pole ∧
      (∀ x, a * g x ≤ remainder p u x) ∧
      (∀ x, (1-a) * g x ≤ room p x - remainder p u x) := by
  obtain ⟨t,k,ht,he,hk,hk',h1,h2,hd⟩ := wedge_data hp hq h h' u
  obtain ⟨w,hw⟩ := gap_direction hp hq u ht he
  let η := min (1-offset p u) (scale p * t)
  have hη : 0 ≤ η := le_min (sub_nonneg.mpr ((offset_bounds hp u).2.trans
    (bias_le hq))) (mul_nonneg (scale_nonneg _) ht.le)
  have hf : rate (bias p) ≤ k^2 * η := by
    unfold η
    rw [mul_min_of_nonneg _ _ (sq_nonneg k)]
    exact le_min h1 h2
  let v := steer hp hq u true
  let v' := (steer hp hq u false).neg
  let g := common v v' w a k η
  have hlow (x) : a * g x ≤ remainder p u x := by
    refine (common_le v v' w x ha ha' hk hη).1.trans ?_
    have hs : 0 ≤ sharedClip v v' (a*k) x :=
      div_nonneg (sub_nonneg.mpr (abs_sub _ _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans
      (shared_pointwise hp hq u (mul_pos ha hk).le x)
  refine ⟨g,common_int _ _ _ _ _ _,hf.trans (common_sum v v' w ha ha' hk hk' hη hd),
    hlow,fun x => ?_⟩
  by_cases hz : |amp p u x| ≤ bias p * |charge pole x|
  · have hr : remainder p u x = 0 := max_eq_right (sub_nonpos.mpr hz)
    have hg := hlow x
    rw [hr] at hg ⊢
    rw [sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha').le
      (nonpos_of_mul_nonpos_right hg ha)).trans (room_pos p x)
  have hr : remainder p u x = |amp p u x| - bias p * |charge pole x| :=
    max_eq_left (sub_nonneg.mpr (le_of_not_ge hz))
  have hs : |charge w x| ≤ lengthMass x := by
    rw [charge,abs_mul,abs_of_nonneg (radial_nonneg _)]
    exact mul_le_mul_of_nonneg_left (lin_bound w x) (radial_nonneg x)
  rw [hr,room,sub_sub_sub_cancel_right]
  exact (common_le v v' w x ha ha' hk hη).2.trans
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hs)).trans (hw x))

#print axioms common_exists
end
end N18.Radial
