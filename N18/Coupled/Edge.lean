import N18.Coupled.Sweep
import N18.Coupled.Chord
import N18.Extension.Strip

/-! # Interpolation across a bias interval
The pair of supporting coefficients may also vary affinely with the bias.
-/
namespace N18.Coupled
open Quadrature Finset
noncomputable section

structure Edge where
  c : ℝ
  S : ℝ
  b : ℝ
  g : ℝ

def Edge.bill (e : Edge) (a v : ℝ) := Bill.mk e.c a v e.b e.g
def Edge.Fits (e : Edge) (d r : ℝ) := 1-d*e.c ≤ r*e.S ∧ 0 ≤ e.S

def Edge.Check (e : Edge) (j : Grid) (q : Pt) (s : List Pt) (a v m : ℝ) :=
  ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t^2+h^2 ≤ 1 →
    estimate j q s (e.bill a v) e.S t h ≤
      2*j.n*((1-a)*(1-e.b)+v*e.g-m^2+40.92378)

variable {j : Grid} {q x : Pt} {s w : List Pt} {e f : Edge} {a v m : ℝ}

theorem check_of_vertices (hq : cover q s) (hx : cover x w)
    (hb : (e.bill a v).Bounded) (hs : 0 ≤ e.S)
    (hv : ∀ p ∈ x :: w, estimate j q s (e.bill a v) e.S p.z p.h ≤
      2*j.n*((1-a)*(1-e.b)+v*e.g-m^2+40.92378)) : e.Check j q s a v m :=
  fun _ _ ht hh he => disk_aux (under_estimate j hq hb hs)
    hx.2 hv he hh hx.1.ge (hx.1.le.trans ht)

variable {l r p : ℝ}

theorem mix_bound (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1)
    (hb : (e.bill a v).Bounded) (hb' : (f.bill a v).Bounded) :
    (pack p a v (l*e.b+r*f.b) (l*e.g+r*f.g)).Bounded := by
  have h1 (u w : ℝ) (hu : |u| ≤ 1) (hw : |w| ≤ 1) : |l*u+r*w| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left hu hl,mul_le_mul_of_nonneg_left hw hr,h]
  exact ⟨hb.1,hb.2.1,h1 _ _ hb.2.2.1 hb'.2.2.1,h1 _ _ hb.2.2.2 hb'.2.2.2⟩

theorem tangent (hp : 1/2 < p) (hq : p < 1) {d y : ℝ}
    (hy : 0 < y) (hd : d^2+y^2 ≤ 1)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1) (he : bias p = l*e.c+r*f.c)
    (h₀ : e.Fits d y) (h₁ : f.Fits d y) :
    scale p ≤ l*e.S+r*f.S := by
  have hc : d*bias p+y*scale p ≤ 1 := by
    linarith only [hd,scale_sq hp hq,sq_nonneg (d-bias p),sq_nonneg (y-scale p)]
  rw [he] at hc
  apply le_of_mul_le_mul_left _ hy
  linarith only [hc,mul_le_mul_of_nonneg_left h₀.1 hl,mul_le_mul_of_nonneg_left h₁.1 hr,h]

theorem horizontal (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1)
    (he : bias p = l*e.c+r*f.c) (a v z T T' : ℝ) :
    (pack p a v (l*e.b+r*f.b) (l*e.g+r*f.g)).fee 1 z (l*T+r*T') ≤
    l*(e.bill a v).fee 1 z T+r*(f.bill a v).fee 1 z T' := by
  have eq (x : ℝ) : l*x+r*x-x=0 := by rw [← add_mul,h,one_mul,sub_self]
  apply Bill.fee_mix hl hr
  · change bias p * z = l*(e.c*z)+r*(f.c*z)
    rw [he]; ring
  · rw [eq]
    have hs : l*(e.bill a v).south 1 z+r*(f.bill a v).south 1 z-
        (pack p a v (l*e.b+r*f.b) (l*e.g+r*f.g)).south 1 z=0 := by
      simp only [pack,Edge.bill,Bill.south,S,he]
      linear_combination (a*(1-0.009620416*(2*1-z-2*kink 0.5 1 z))+v*H 1 z)*h
    rw [hs,abs_zero]
  · rw [eq]
    have hn : l*(e.bill a v).north 1 z+r*(f.bill a v).north 1 z-
        (pack p a v (l*e.b+r*f.b) (l*e.g+r*f.g)).north 1 z=0 := by
      simp only [pack,Edge.bill,Bill.north,N,he]
      linear_combination (a*(4.31*(0.228*1-z+kink 0.228 1 z)-0.2*z))*h
    rw [hn,abs_zero]

theorem interpolate_grid (j : Grid) (hq : cover q s)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1) (he : bias p = l*e.c+r*f.c)
    (hb : (e.bill a v).Bounded) (hb' : (f.bill a v).Bounded)
    (hS : scale p ≤ l*e.S+r*f.S) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    estimate j q s (pack p a v (l*e.b+r*f.b) (l*e.g+r*f.g)) (scale p) t u ≤
      l*estimate j q s (e.bill a v) e.S t u+r*estimate j q s (f.bill a v) f.S t u := by
  refine area_mix hq fun z y _ hy => ?_
  unfold row
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hj := j.nonneg hi
  have ht := scale_nonneg p
  let k := u*j.Y i*y
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg hu hj) hy
  have he' : scale p*u*j.Y i*y ≤ (l*e.S+r*f.S)*k := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hS hk)
    unfold k; exact le_of_eq (by ring)
  apply (Bill.both_mono (mix_bound (p:=p) hl hr h hb hb') z (t*z) (by positivity) he').trans
  unfold Bill.both
  have x := horizontal hl hr h he a v z (t*z+e.S*u*j.Y i*y) (t*z+f.S*u*j.Y i*y)
  have x' := horizontal hl hr h he a v z (t*z-e.S*u*j.Y i*y) (t*z-f.S*u*j.Y i*y)
  rw [show l*(t*z+e.S*u*j.Y i*y)+r*(t*z+f.S*u*j.Y i*y)=t*z+(l*e.S+r*f.S)*k by
      unfold k; linear_combination (t*z)*h] at x
  rw [show l*(t*z-e.S*u*j.Y i*y)+r*(t*z-f.S*u*j.Y i*y)=t*z-(l*e.S+r*f.S)*k by
      unfold k; linear_combination (t*z)*h] at x'
  linarith only [x,x']

theorem grid_valid (hQ : cover q s)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (h : l+r=1) (he : bias p = l*e.c+r*f.c)
    (hb : (e.bill a v).Bounded) (hb' : (f.bill a v).Bounded)
    (hS : scale p ≤ l*e.S+r*f.S)
    (h₀ : e.Check j q s a v m) (h₁ : f.Check j q s a v m) :
    Pass p a v (l*e.b+r*f.b) (l*e.g+r*f.g) m := by
  intro x
  let u := Real.sqrt (1-x.z^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hx : x.z^2+u^2=1 := by
    rw [show u^2 = 1-x.z^2 from Real.sq_sqrt (by nlinarith [x.unit,sq_nonneg x.x,sq_nonneg x.y])]
    ring
  have ht : |x.z|^2+u^2 ≤ 1 := by rw [sq_abs,hx]
  have hA := mean_upper j hQ p x (mix_bound hl hr h hb hb') hu hx
  have hB := interpolate_grid j hQ hl hr h he hb hb' hS |x.z| hu
  have hC := mul_le_mul_of_nonneg_left (h₀ _ _ (abs_nonneg _) hu ht) hl
  have hD := mul_le_mul_of_nonneg_left (h₁ _ _ (abs_nonneg _) hu ht) hr
  have hE := (hA.trans hB).trans (add_le_add hC hD)
  have hn : (0:ℝ) < j.n := by exact_mod_cast j.pos
  have hh : _ ≤ 2*j.n*((1-a)*(1-(l*e.b+r*f.b))+v*(l*e.g+r*f.g)-m^2+40.92378) :=
    hE.trans (le_of_eq (by linear_combination (2*(j.n:ℝ)*(1-a-m^2+40.92378))*h))
  linarith only [le_of_mul_le_mul_left hh (by positivity)]

#print axioms grid_valid
end
end N18.Coupled

