import N18.IntervalGrid

namespace N18.Quadrature
open Radial
noncomputable section

theorem mix_at {x a b : ℝ} (hl : a ≤ x) (hu : x ≤ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ x = u*a+v*b := by
  rcases (hl.trans hu).eq_or_lt with he|he
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hm := sub_pos.mpr he
  refine ⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr hu) hm.le,
    div_nonneg (sub_nonneg.mpr hl) hm.le,?_,?_⟩ <;> field_simp <;> ring

theorem grid_valid {g : Grid} {q : Pt} {s : List Pt} (hQ : cover q s)
    {k : Knot} (hab : k.a ≤ k.b)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hd' : d^2+r^2 ≤ 1)
    {e f : Edge} (hb : e.Fits d r) (hf : f.Fits d r)
    (h₀ : e.Pass g q s k) (h₁ : f.Pass g q s k)
    {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hl : e.c ≤ bias p) (hu : bias p ≤ f.c) : k.Valid p := by
  obtain ⟨u,v,hu',hv,h,he⟩ := mix_at hl hu
  have hK := tangent_lower (bias_pos hp) hd hu' hv h he hb hf
  have hS := tangent_upper hp hq hr hd' hu' hv h he hb hf
  intro x
  let m := Real.sqrt (1-x.z^2)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hx : x.z^2+m^2=1 := by
    rw [show m^2 = 1-x.z^2 from Real.sq_sqrt (by nlinarith [x.unit,sq_nonneg x.x,sq_nonneg x.y])]
    ring
  have ht : |x.z|^2+m^2 ≤ 1 := by rw [sq_abs,hx]
  have hA := balance_upper g hQ p x hab hm hx
  have hB := interpolate_grid g hQ hab hu' hv h he hK hS |x.z| hm
  have hC := mul_le_mul_of_nonneg_left (h₀ _ _ (abs_nonneg _) hm ht) hu'
  have hD := mul_le_mul_of_nonneg_left (h₁ _ _ (abs_nonneg _) hm ht) hv
  have hE := (hA.trans hB).trans (add_le_add hC hD)
  rw [← add_mul,h,one_mul] at hE
  have hn : (0:ℝ) < g.n := by exact_mod_cast g.pos
  exact (le_sub_iff_add_le.mp (le_of_mul_le_mul_left hE (by positivity)))

#print axioms grid_valid
end
end N18.Quadrature
