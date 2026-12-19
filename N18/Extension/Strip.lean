import N18.Extension.Sweep
import N18.Extension.Anchors
import N18.GridValid

/-!
# Interpolation across a bias interval

Use a supporting line of the circle for the horizontal coefficient,
and the supporting line of a shifted reciprocal for the first draw.
-/
namespace N18.Extension
open Quadrature Radial Finset
noncomputable section

structure Edge where
  c : ℝ
  K : ℝ
  S : ℝ

def Edge.Fits (e : Edge) (d r : ℝ) : Prop :=
  (e.K-e.c-δ)*(denom d)^2 ≤ (1-2*δ)^2*(2*denom d-denom e.c) ∧ 1-d*e.c ≤ r*e.S ∧ 0 ≤ e.S

def Edge.Pass (e : Edge) (g : Grid) (q : Pt) (s : List Pt) (k : Anchor) :=
  ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t^2+h^2 ≤ 1 →
   estimate g q s k.a k.b e.c e.K e.S t h ≤
    2*g.n*((1-k.a)*(1-k.b)-k.margin^2+adjustment k.a k.b)

theorem pass_of_vertices {g : Grid} {q x : Pt} {s w : List Pt}
    (hq : cover q s) (hx : cover x w) {e : Edge} {k : Anchor} (hab : k.a ≤ k.b) (hs : 0 ≤ e.S)
    (hv : ∀ p ∈ x :: w, estimate g q s k.a k.b e.c e.K e.S p.z p.h ≤
        2*g.n*((1-k.a)*(1-k.b)-k.margin^2+adjustment k.a k.b)) : e.Pass g q s k :=
  fun _ _ ht hh he => disk_aux (under_estimate g hq hab _ _ hs)
    hx.2 hv he hh hx.1.ge (hx.1.le.trans ht)

variable {d r p u v : ℝ} {e f : Edge}

theorem tangent_lower (hc : 0 < bias p) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : bias p = u*e.c+v*f.c)
    (hb : e.Fits d r) (hf : f.Fits d r) :
    u*e.K+v*f.K ≤ slope (bias p) := by
  have hl : (u*e.K+v*f.K-bias p-δ)*(denom d)^2 ≤
      (1-2*δ)^2*(2*denom d-denom (bias p)) := by
    rw [he]
    have e₁ := mul_le_mul_of_nonneg_left hb.1 hu
    have e₂ := mul_le_mul_of_nonneg_left hf.1 hv
    unfold denom at *
    linear_combination e₁ + e₂ + (δ*(d+5*δ/2)^2+(1-2*δ)^2*(2*(d+5*δ/2)-5*δ/2))*h
  have ht : 0 < denom (bias p) := by unfold denom δ; positivity
  have ht' : 0 < denom d := by unfold denom δ; positivity
  unfold slope
  rw [← sub_le_iff_le_add' ,le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht')
  linarith only [mul_le_mul_of_nonneg_right hl ht.le,
    mul_nonneg (sq_nonneg (1-2*δ)) (sq_nonneg (denom (bias p)-denom d))]

theorem tangent_upper (hp : 1/2 < p) (hq : p < 1) (hr : 0 < r) (hd : d^2+r^2 ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : bias p = u*e.c+v*f.c)
    (hb : e.Fits d r) (hf : f.Fits d r) :
    scale p ≤ u*e.S+v*f.S := by
  have hc : d*bias p+r*scale p ≤ 1 := by
    linarith only [hd,scale_sq hp hq,sq_nonneg (d-bias p),sq_nonneg (r-scale p)]
  rw [he] at hc
  apply le_of_mul_le_mul_left _ hr
  linarith only [hc,mul_le_mul_of_nonneg_left hb.2.1 hu,mul_le_mul_of_nonneg_left hf.2.1 hv,h]

theorem interpolate_grid (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    {k : Anchor} (hab : k.a ≤ k.b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : bias p = u*e.c+v*f.c)
    (hK : u*e.K+v*f.K ≤ slope (bias p)) (hS : scale p ≤ u*e.S+v*f.S)
    (t : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    estimate g q s k.a k.b (bias p) (slope (bias p)) (scale p) t m ≤
      u*estimate g q s k.a k.b e.c e.K e.S t m + v*estimate g q s k.a k.b f.c f.K f.S t m := by
  refine area_mix hq fun z y hz hy => ?_
  unfold row
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have ht := g.nonneg hi
  have hs := scale_nonneg p
  refine pair_mix hab hu hv h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [← add_mul,h,one_mul]) (by rw [he]; ring) ?_
    (by rw [← add_mul,h,one_mul]) (by positivity) ?_
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hK hz)
  · linarith only [mul_le_mul_of_nonneg_right hS (mul_nonneg (mul_nonneg hm ht) hy)]


theorem grid_valid {g : Grid} {q : Pt} {s : List Pt} (hQ : cover q s)
    {k : Anchor} (ha : 0 ≤ k.a) (hab : k.a ≤ k.b)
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
  have hA := mean_upper g hQ p x ha hab hm hx
  have hB := interpolate_grid g hQ hab hu' hv h he hK hS |x.z| hm
  have hC := mul_le_mul_of_nonneg_left (h₀ _ _ (abs_nonneg _) hm ht) hu'
  have hD := mul_le_mul_of_nonneg_left (h₁ _ _ (abs_nonneg _) hm ht) hv
  have hE := (hA.trans hB).trans (add_le_add hC hD)
  rw [← add_mul,h,one_mul] at hE
  have hn : (0:ℝ) < g.n := by exact_mod_cast g.pos
  linarith only [le_of_mul_le_mul_left hE (by positivity)]


end
end N18.Extension
