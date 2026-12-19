import N18.Coupled.Convex
import N18.AngularArea

/-!
# Quadrature for the corrected cost

The sum over a complete orbit is bounded using the angular polygon.
The latitude bound is then the area of a polygonal line. The result
holds for every direction, including the pole.
-/

namespace N18.Coupled
open Radial Quadrature MeasureTheory Finset
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def paid (p : ℝ) (u : Direction) (a v b d : ℝ) (x : E) :=
  adjusted p u a v b d x + adjusted p u a v b d (flipPole x)

def sweep (p : ℝ) (u : Direction) (a v b d : ℝ) (n : ℕ) (x : E) :=
  ∑ i ∈ range (n+n), paid p u a v b d (turn (i*(2*step n)) x)

theorem paid_int (p : ℝ) (u : Direction) (a v b d : ℝ) : Integrable (paid p u a v b d) :=
  (adjusted_int p u a v b d).add (flipPole.measurePreserving.integrable_comp_of_integrable (adjusted_int _ _ _ _ _ _))

theorem sweep_int (p : ℝ) (u : Direction) (a v b d : ℝ) (n : ℕ) :
    Integrable (sweep p u a v b d n) :=
  integrable_finsetSum _ (fun i _ => (turn ((i:ℝ)*(2*step n))).measurePreserving.integrable_comp_of_integrable
    (paid_int p u a v b d))

theorem sweep_mean (p : ℝ) (u : Direction) (a v b d : ℝ) (n : ℕ) :
    ∫ x, sweep p u a v b d n x = 4 * n * ∫ x, adjusted p u a v b d x := by
  have hi (t) : Integrable (fun x => paid p u a v b d (turn t x)) :=
    (turn t).measurePreserving.integrable_comp_of_integrable (paid_int _ _ _ _ _ _)
  have hi' : Integrable (fun x => adjusted p u a v b d (flipPole x)) :=
    flipPole.measurePreserving.integrable_comp_of_integrable (adjusted_int _ _ _ _ _ _)
  unfold sweep
  rw [integral_finsetSum _ (fun i _ => hi _)]
  simp only [change_var _ (paid p u a v b d),sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
  unfold paid
  rw [integral_add (adjusted_int p u a v b d) hi',change_var]
  ring


def pack (p a v b d : ℝ) := Bill.mk (bias p) a v b d

theorem paid_eq (p : ℝ) (u : Direction) (a v b d : ℝ) (x : E) :
    paid p u a v b d x = (pack p a v b d).both (lengthMass x) |charge pole x|
      (|u.z| * |charge pole x|) (scale p * flatten u x) := by
  have hl : lengthMass (flipPole x) = lengthMass x := by
    simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]
  have hq (v : Direction) : charge v (flipPole x) =
      2*charge pole x*dot v pole-charge v x := by
    unfold flipPole
    simp only [charge,reflect_lin,radial,LinearIsometryEquiv.norm_map]
    ring
  have hz : charge pole (flipPole x) = charge pole x := by
    rw [hq,show dot pole pole = 1 by norm_num [dot,pole]]
    ring
  have ht : flatten u (flipPole x) = -flatten u x := by
    simp [flatten,hq,dot,first,second,pole]
    ring

  have he (y) : amp p u y = scale p * flatten u y + u.z * charge pole y := rfl
  rw [paid,fee_at,fee_at]
  simp only [hl,he,hz,ht]
  rw [add_comm (scale p * flatten u x),mul_neg,add_comm (-(scale p * flatten u x)),
    ← sub_eq_add_neg,← abs_mul]
  change (pack p a v b d).both (lengthMass x) |charge pole x|
    (u.z*charge pole x) (scale p * flatten u x) = _
  rcases le_total 0 (u.z*charge pole x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Bill.both_even_left]

variable {a v b d h : ℝ}

def row (g : Grid) (q : Bill) (S t h z y : ℝ) :=
  ∑ i ∈ range g.n, q.both 1 z (t*z) (S*h*g.Y i*y)

theorem row_under (g : Grid) {q : Bill} (hq : q.Bounded) (t : ℝ)
    {S : ℝ} (hs : 0 ≤ S) (hh : 0 ≤ h) :
    Under (row g q S t h) :=
  Under.sum _ (fun i z y => q.both 1 z (t*z) (S*h*g.Y i*y))
    (fun _i hi => Bill.both_latitude hq t (mul_nonneg (mul_nonneg hs hh) (g.nonneg hi)))

theorem row_direction (g : Grid) {q : Bill} (hq : q.Bounded) (z : ℝ) {S : ℝ} (hs : 0 ≤ S)
    {y : ℝ} (hy : 0 ≤ y) :
    Under (fun t h => row g q S t h z y) := by
  have he (h i) : S*h*g.Y i*y = h*(S*g.Y i*y) := by ring
  simp only [row,he]
  exact Under.sum _ (fun i t h => q.both 1 z (t*z) (h*(S*g.Y i*y)))
    (fun i hi => Bill.both_direction hq _ (mul_nonneg (mul_nonneg hs (g.nonneg hi)) hy))

theorem paid_turn (p : ℝ) (u : Direction) (x : E) (h y t w : ℝ)
    (hy : flatten u (turn w x) = lengthMass x * h * y * Real.cos (t+w)) :
    paid p u a v b d (turn w x) = lengthMass x *
      (pack p a v b d).both 1 |height x| (|u.z| * |height x|) (scale p*h*y*Real.cos (t+w)) := by
  have hl : lengthMass (turn w x) = lengthMass x := by
    simp only [lengthMass,radial,LinearIsometryEquiv.norm_map]
  rw [paid_eq,turn_pole,abs_neg,hy,hl,pole_eq,abs_mul,
    abs_of_nonneg (length_nonneg x),← Bill.both_mul (length_nonneg x)]
  congr 1 <;> ring

theorem sweep_upper (g : Grid) (p : ℝ) (u : Direction) (hq : (pack p a v b d).Bounded)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) (x : E) :
    ∃ y, |height x|^2+y^2 ≤ 1 ∧ 0 ≤ y ∧
      sweep p u a v b d g.n x ≤ lengthMass x *
        (2*row g (pack p a v b d) (scale p) |u.z| h |height x| y) := by
  obtain ⟨y,t,hY,hy,ht⟩ := around_pole u x hh hu
  refine ⟨y,hY,hy,?_⟩
  let z := |height x|
  let X := |u.z| * z
  let k := scale p*h*y
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (scale_nonneg _) hh) hy
  have he (r) : (pack p a v b d).both 1 z X (k*(-r)) =
      (pack p a v b d).both 1 z X (k*r) := by rw [mul_neg,Bill.both_even_right]
  unfold sweep
  simp_rw [fun w => paid_turn (a:=a) (v:=v) (b:=b) (d:=d) p u x h y t w (ht w),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (length_nonneg x)
  refine (orbit_bound (Bill.both_along hq z X k) he g.pos t).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  unfold row
  refine sum_le_sum fun i hi => ?_
  exact Bill.both_mono hq _ _ (mul_nonneg hk (node_nonneg g.pos _ (mem_range.mp hi)))
    ((mul_le_mul_of_nonneg_left (g.upper i (mem_range.mp hi)) hk).trans_eq (by unfold k; ring))

def estimate (g : Grid) (q : Pt) (s : List Pt) (k : Bill) (S t h : ℝ) :=
  area (row g k S t h) q s

theorem under_estimate (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    {k : Bill} {S : ℝ} (hk : k.Bounded) (hS : 0 ≤ S) :
    Under (estimate g q s k S) := by
  intro x y x' y' u v t hx hx' hy hy' hu hv he ht ht'
  exact area_mix hq fun z r _ hr => row_direction g hk z hS hr
    x y x' y' u v t hx hx' hy hy' hu hv he ht ht'

theorem mean_upper (g : Grid) {q : Pt} {s : List Pt} (hq : cover q s)
    (p : ℝ) (u : Direction) (hk : (pack p a v b d).Bounded)
    (hh : 0 ≤ h) (hu : u.z^2+h^2=1) :
    2*g.n * (average p u a v b d + 40.92378) ≤
      estimate g q s (pack p a v b d) (scale p) |u.z| h := by
  let F := row g (pack p a v b d) (scale p) |u.z| h
  have hf : Under F := row_under g hk _ (scale_nonneg p) hh
  have he : Under (fun z y => 2*F z y) := by simpa only [two_mul] using hf.add hf
  have hl := latitude_upper _ he hq _ (sweep_int p u a v b d g.n) (sweep_upper g p u hk hh hu)
  have hA : area (fun z y => 2*F z y) q s = 2 * area F q s := by
    simpa using area_line F F 2 0 q s
  rw [sweep_mean,hA,adjusted_total] at hl
  apply le_of_mul_le_mul_left _ (total_pos pole)
  change total pole * _ ≤ total pole * area F q s
  linarith only [hl]

#print axioms mean_upper
end
end N18.Coupled

