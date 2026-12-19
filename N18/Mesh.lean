import N18.OrbitSum

/-!
# Covering a quadrant of a disk by line segments

The squared determinant test certifies that a segment stays outside
the unit circle. Convexity and monotonicity then extend vertex bounds
to all points of the disk.
-/
namespace N18.Quadrature
noncomputable section

structure Pt where
  z : ℝ
  h : ℝ

def Pt.Link (p q : Pt) : Prop :=
  p.z < q.z ∧ 0 ≤ p.h ∧ 0 ≤ q.h ∧
    (q.z-p.z)^2+(q.h-p.h)^2 ≤ (q.z*p.h-p.z*q.h)^2

def chain (p : Pt) : List Pt → Prop
  | [] => p.z = 1 ∧ 0 ≤ p.h
  | q :: s => p.Link q ∧ chain q s

def cover (p : Pt) (s : List Pt) : Prop :=
  p.z = 0 ∧ chain p s

theorem chain_le {p : Pt} {s : List Pt} (hp : chain p s) : p.z ≤ 1 := by
  induction s generalizing p with
  | nil => exact le_of_eq hp.1
  | cons q s ih => exact hp.1.1.le.trans (ih hp.2)

theorem Pt.Link.high {p q : Pt} (h : p.Link q) {u v : ℝ}
    (_hu : 0 ≤ u) (_hv : 0 ≤ v) (he : u+v=1) :
    1 ≤ (u*p.z+v*q.z)^2 + (u*p.h+v*q.h)^2 := by
  have hn : 0 < (q.z-p.z)^2+(q.h-p.h)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr h.1)) (sq_nonneg _)
  have hl : (q.z-p.z)*(u*p.h+v*q.h) - (q.h-p.h)*(u*p.z+v*q.z) =
      q.z*p.h-p.z*q.h := by
    linear_combination (q.z*p.h-p.z*q.h)*he
  apply le_of_mul_le_mul_left _ hn
  rw [mul_one]
  refine h.2.2.2.trans ?_
  rw [← hl]
  linarith only [sq_nonneg ((q.z-p.z)*(u*p.z+v*q.z)+(q.h-p.h)*(u*p.h+v*q.h))]

theorem Pt.Link.spans {p q : Pt} (h : p.Link q) {z y : ℝ}
    (he : z^2+y^2 ≤ 1) (hl : p.z ≤ z) (hr : z ≤ q.z) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ u*p.z+v*q.z=z ∧ y ≤ u*p.h+v*q.h := by
  have hm := sub_pos.mpr h.1
  let u := (q.z-z)/(q.z-p.z)
  let v := (z-p.z)/(q.z-p.z)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr) hm.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hl) hm.le
  have h1 : u+v=1 := by
    unfold u v
    field_simp
    ring
  have h2 : u*p.z+v*q.z=z := by
    unfold u v
    field_simp
    ring
  refine ⟨u,v,hu,hv,h1,h2,?_⟩
  have hh := h.high hu hv h1
  rw [h2] at hh
  have h3 := add_nonneg (mul_nonneg hu h.2.1) (mul_nonneg hv h.2.2.1)
  nlinarith only [hh,he,h3]

def Under (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y x' y' u v t : ℝ, 0 ≤ x → 0 ≤ x' → 0 ≤ y → 0 ≤ y' →
    0 ≤ u → 0 ≤ v → u+v=1 → 0 ≤ t → t ≤ u*y+v*y' →
    F (u*x+v*x') t ≤ u*F x y+v*F x' y'

theorem segment {F : ℝ → ℝ → ℝ} (hF : Under F)
    {p q : Pt} (h : p.Link q) (hn : 0 ≤ p.z)
    {x y : ℝ} (he : x^2+y^2 ≤ 1) (hy : 0 ≤ y)
    (hl : p.z ≤ x) (hr : x ≤ q.z) :
    F x y ≤ F p.z p.h + ((x-p.z)/(q.z-p.z))*(F q.z q.h - F p.z p.h) := by
  obtain ⟨u,v,hu,hv,h1,h2,h3⟩ := h.spans he hl hr
  have h4 := hF p.z p.h q.z q.h u v y hn (hn.trans h.1.le) h.2.1 h.2.2.1 hu hv h1 hy h3
  have hv' : (x-p.z)/(q.z-p.z)=v := by
    rw [div_eq_iff (sub_pos.mpr h.1).ne']
    linarith only [h2,congrArg (· * p.z) h1]
  rw [h2] at h4
  rw [hv']
  linarith only [h4,congrArg (· * F p.z p.h) h1]

theorem disk_aux {F : ℝ → ℝ → ℝ} (hF : Under F) {B : ℝ}
    {p : Pt} {s : List Pt} (hp : chain p s)
    (bound : ∀ v ∈ p :: s, F v.z v.h ≤ B)
    {x y : ℝ} (he : x^2+y^2 ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ p.z) (hl : p.z ≤ x) :
    F x y ≤ B := by
  induction s generalizing p with
  | nil =>
    have hx : x = p.z := by
      have hw : p.z = 1 := hp.1
      nlinarith [sq_nonneg y]
    have h0 : y = 0 := by
      have hw : p.z = 1 := hp.1
      rw [hx,hw] at he
      nlinarith
    rw [hx,h0]
    refine le_trans ?_ (bound p (by simp))
    simpa using hF p.z p.h p.z p.h 1 0 0 hz hz hp.2 hp.2 (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by simpa using (show 0 ≤ p.h from hp.2))
  | cons q s ih =>
    rcases le_total x q.z with h|h
    · obtain ⟨u,v,hu,hv,h1,h2,h3⟩ := hp.1.spans he hl h
      have ha := hF p.z p.h q.z q.h u v y hz (hz.trans hp.1.1.le)
         hp.1.2.1 hp.1.2.2.1 hu hv h1 hy h3
      rw [h2] at ha
      linarith only [ha,mul_le_mul_of_nonneg_left (bound p (by simp)) hu,
        mul_le_mul_of_nonneg_left (bound q (by simp)) hv,congrArg (· * B) h1]
    · exact ih hp.2 (fun v hv => bound v (List.mem_cons_of_mem _ hv))
        (hz.trans hp.1.1.le) h

#print axioms disk_aux
end
end N18.Quadrature
