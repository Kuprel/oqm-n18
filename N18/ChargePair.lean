import N18.Horizontal

namespace N18.Radial
open MeasureTheory Quadrature Finset
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def flipPole := (ℝ ∙ vec pole).reflection

def paid (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  bill p u a b x + bill p u a b (flipPole x)

def sweep (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) (x : E) :=
  ∑ i ∈ range (n+n), paid p u a b (turn (i*(2*step n)) x)

theorem paid_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (paid p u a b) :=
  (bill_int p u a b).add (flipPole.measurePreserving.integrable_comp_of_integrable (bill_int _ _ _ _))

theorem sweep_int (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) :
    Integrable (sweep p u a b n) :=
  integrable_finsetSum _ (fun i _ => (turn ((i:ℝ)*(2*step n))).measurePreserving.integrable_comp_of_integrable
    (paid_int p u a b))

theorem sweep_mean (p : ℝ) (u : Direction) (a b : ℝ) (n : ℕ) :
    ∫ x, sweep p u a b n x = 4 * n * ∫ x, bill p u a b x := by
  have hi (t) : Integrable (fun x => paid p u a b (turn t x)) :=
    (turn t).measurePreserving.integrable_comp_of_integrable (paid_int _ _ _ _)
  have hi' : Integrable (fun x => bill p u a b (flipPole x)) :=
    flipPole.measurePreserving.integrable_comp_of_integrable (bill_int _ _ _ _)
  unfold sweep
  rw [integral_finsetSum _ (fun i _ => hi _)]
  simp only [change_var _ (paid p u a b),sum_const,card_range,nsmul_eq_mul,Nat.cast_add]
  unfold paid
  rw [integral_add (bill_int p u a b) hi',change_var]
  ring

theorem paid_eq (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :
    paid p u a b x = both a b (lengthMass x) (bias p * |charge pole x|)
      ((bias p + 1 / bias p)*|charge pole x|) (|u.z| * |charge pole x|) (scale p * flatten u x) := by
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
  have hprice (T) : price (bias p) a b (lengthMass x) |charge pole x| T =
      fee a b (lengthMass x) (bias p * |charge pole x|) ((bias p+1/bias p)*|charge pole x|) T := by
    simp only [price,taper,fee,mul_assoc]
  have he (y) : amp p u y = scale p * flatten u y + u.z * charge pole y := rfl
  unfold paid bill
  rw [hl,he,he,hz,ht,hprice,hprice,add_comm (scale p * flatten u x),mul_neg,
    add_comm (-(scale p * flatten u x)),← sub_eq_add_neg,← abs_mul]
  change both a b (lengthMass x) (bias p * |charge pole x|)
    ((bias p + 1/bias p) * |charge pole x|) (u.z*charge pole x) (scale p * flatten u x) = _
  rcases le_total 0 (u.z*charge pole x) with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,both_even_left]

#print axioms sweep_mean
end
end N18.Radial
