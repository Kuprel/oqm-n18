import N18.AngularArea

/-!
# Rigorous interpolation over the entanglement parameter

The grid estimates are jointly convex in the three coefficients c, K
and S. The tangent to c + 1/c supplies a lower bound. A support line
of the unit circle supplies an upper bound on the scale.
-/
namespace N18.Quadrature
open Finset Radial
noncomputable section

structure Edge where
  c : ℝ
  K : ℝ
  S : ℝ

def Edge.Fits (e : Edge) (d r : ℝ) : Prop :=
  (e.K-e.c)*d^2 ≤ 2*d-e.c ∧ 1-d*e.c ≤ r*e.S ∧ 0 ≤ e.S

def Edge.Pass (e : Edge) (g : Grid) (q : Pt) (s : List Pt) (k : Knot) :=
  ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t^2+h^2 ≤ 1 →
   estimate g q s k.a k.b e.c e.K e.S t h ≤
    2*g.n*((1-k.a)*(1-k.b)-k.margin^2)

theorem pass_of_vertices {g : Grid} {q x : Pt} {s w : List Pt}
    (hq : cover q s) (hx : cover x w) {e : Edge} {k : Knot} (hab : k.a ≤ k.b) (hs : 0 ≤ e.S)
    (hv : ∀ p ∈ x :: w, estimate g q s k.a k.b e.c e.K e.S p.z p.h ≤
        2*g.n*((1-k.a)*(1-k.b)-k.margin^2)) : e.Pass g q s k :=
  fun _ _ ht hh he => disk_aux (under_estimate g hq hab _ _ hs)
    hx.2 hv he hh hx.1.ge (hx.1.le.trans ht)

variable {d r p u v : ℝ} {e f : Edge}

theorem tangent_lower (hc : 0 < bias p) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : bias p = u*e.c+v*f.c)
    (hb : e.Fits d r) (hf : f.Fits d r) :
    u*e.K+v*f.K ≤ bias p+1/bias p := by
  have hl : (u*e.K+v*f.K-bias p)*d^2 ≤ 2*d-bias p := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hb.1 hu,mul_le_mul_of_nonneg_left hf.1 hv,
      congrArg (· * (2*d)) h]
  rw [← sub_le_iff_le_add' ,le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  linarith only [mul_le_mul_of_nonneg_right hl hc.le,sq_nonneg (bias p-d)]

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
    {k : Knot} (hab : k.a ≤ k.b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : bias p = u*e.c+v*f.c)
    (hK : u*e.K+v*f.K ≤ bias p+1/bias p) (hS : scale p ≤ u*e.S+v*f.S)
    (t : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    estimate g q s k.a k.b (bias p) (bias p+1/bias p) (scale p) t m ≤
      u*estimate g q s k.a k.b e.c e.K e.S t m + v*estimate g q s k.a k.b f.c f.K f.S t m := by
  refine area_mix hq fun z y hz hy => ?_
  unfold row
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have ht := g.nonneg hi
  have hs := scale_nonneg p
  refine both_mix hab hu hv h _ _ _ _ _ _ _ _ _ _ _ _ (by rw [he]; ring) ?_
    (by rw [← add_mul,h,one_mul]) (by positivity) ?_
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hK hz)
  · linarith only [mul_le_mul_of_nonneg_right hS (mul_nonneg (mul_nonneg hm ht) hy)]

end
end N18.Quadrature
