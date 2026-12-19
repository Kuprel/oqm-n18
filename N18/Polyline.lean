import N18.Mesh

namespace N18.Quadrature
noncomputable section

/-- The change along one segment, with the argument clipped at the endpoints. -/
def part (p q : Pt) (z : ℝ) :=
  (max (z-p.z) 0 - max (z-q.z) 0)/(q.z-p.z)

def changes (F : ℝ → ℝ → ℝ) (p : Pt) : List Pt → ℝ → ℝ
  | [], _ => 0
  | q :: s, z => part p q z * (F q.z q.h - F p.z p.h) + changes F q s z

def area (F : ℝ → ℝ → ℝ) (p : Pt) : List Pt → ℝ
  | [] => 0
  | q :: s => (q.z-p.z) * (F p.z p.h+F q.z q.h) / 2 + area F q s

theorem changes_zero (F : ℝ → ℝ → ℝ) {p : Pt} {s : List Pt} (hp : chain p s)
    {z : ℝ} (hz : z ≤ p.z) : changes F p s z = 0 := by
  induction s generalizing p with
  | nil => rfl
  | cons q s ih =>
    have hq := hz.trans hp.1.1.le
    rw [changes, ih hp.2 hq,part,max_eq_right (sub_nonpos.mpr hz), max_eq_right (sub_nonpos.mpr hq)]
    simp

theorem changes_upper {F : ℝ → ℝ → ℝ} (hF : Under F)
    {p : Pt} {s : List Pt} (hp : chain p s)
    {x y : ℝ} (he : x^2+y^2 ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ p.z) (hl : p.z ≤ x) :
    F x y ≤ F p.z p.h + changes F p s x := by
  induction s generalizing p with
  | nil =>
    have hw : p.z = 1 := hp.1
    have hx : x = p.z := by nlinarith [sq_nonneg y]
    have h0 : y = 0 := by rw [hx,hw] at he; nlinarith
    rw [hx,h0,changes,add_zero]
    simpa using hF p.z p.h p.z p.h 1 0 0 hz hz hp.2 hp.2 (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by simpa using (show 0 ≤ p.h from hp.2))
  | cons q s ih =>
    rw [changes,part,max_eq_left (sub_nonneg.mpr hl)]
    rcases le_total x q.z with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,changes_zero F hp.2 h,add_zero]
      exact segment hF hp.1 hz he hy hl h
    · rw [max_eq_left (sub_nonneg.mpr h),sub_sub_sub_cancel_left,
         div_self (sub_pos.mpr hp.1.1).ne',one_mul]
      linarith only [ih hp.2 (hz.trans hp.1.1.le) h]

theorem Under.add {F G : ℝ → ℝ → ℝ} (hF : Under F) (hG : Under G) :
    Under (fun z h => F z h + G z h) := by
  intro x y x' y' u v t hx hx' hy hy' hu hv h1 ht ht'
  linarith only [hF x y x' y' u v t hx hx' hy hy' hu hv h1 ht ht',
    hG x y x' y' u v t hx hx' hy hy' hu hv h1 ht ht']

theorem Under.sum {ι : Type} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (h : ∀ i ∈ s, Under (F i)) :
    Under (fun z y => ∑ i ∈ s, F i z y) := by
  intro x y x' y' u v t hx hx' hy hy' hu hv h1 ht ht'
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => h i hi x y x' y' u v t hx hx' hy hy' hu hv h1 ht ht'

#print axioms changes_upper
end
end N18.Quadrature
