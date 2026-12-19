import N18.Hinge
import N18.LatitudeDraw

namespace N18.Radial
open MeasureTheory
open scoped Classical
noncomputable section
variable {c p : ℝ}

def price (c a b L Z T : ℝ) : ℝ :=
  let M := max |T| (c*Z)
  max (M-a*L-(1-a)*c*Z) 0 +
  max (M-a*L+(1-a)*c*Z-(b-a)*taper c L Z) 0

def bill (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  price (bias p) a b (lengthMass x) |charge pole x| (amp p u x)

def balance (p : ℝ) (u : Direction) (a b : ℝ) :=
  (∫ x, bill p u a b x) / (2 * total pole)

def topFee (p : ℝ) (u : Direction) (x : E) :=
  remainder p u x + 2*bias p*|charge pole x|

theorem topFee_int (p : ℝ) (u : Direction) : Integrable (topFee p u) :=
  (remainder_int p u).add ((int_charge pole).abs.const_mul _)

def north2 (c : ℝ) (x : E) := lengthMass x + c*|charge pole x| - slopeLaw c x
def south2 (c : ℝ) (x : E) := lengthMass x - c*|charge pole x|

theorem north2_int (c : ℝ) : Integrable (north2 c) :=
  (lengthMass_int.add ((int_charge pole).abs.const_mul _)).sub (slope_int _)
theorem south2_int (c : ℝ) : Integrable (south2 c) :=
  lengthMass_int.sub ((int_charge pole).abs.const_mul _)

def above (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :=
  topFee p u x - a * north2 (bias p) x - b * slopeLaw (bias p) x
def below (p : ℝ) (u : Direction) (a : ℝ) (x : E) :=
  remainder p u x - a * south2 (bias p) x

theorem above_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (above p u a b) :=
  ((topFee_int p u).sub ((north2_int _).const_mul a)).sub ((slope_int _).const_mul b)
theorem below_int (p : ℝ) (u : Direction) (a : ℝ) : Integrable (below p u a) :=
  (remainder_int p u).sub ((south2_int _).const_mul a)

theorem bill_eq (p : ℝ) (u : Direction) (a b : ℝ) (x : E) :
    bill p u a b x = max (below p u a x) 0 + max (above p u a b x) 0 := by
  unfold bill price above below south2 north2 topFee remainder slopeLaw
  have he (x y : ℝ) : max (x-y) 0 = max x y - y := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [he |(amp p u x)| (bias p * |charge pole x|)]
  congr 2 <;> ring

theorem bill_int (p : ℝ) (u : Direction) (a b : ℝ) : Integrable (bill p u a b) := by
  rw [funext (bill_eq p u a b)]
  exact (below_int _ _ _).pos_part.add (above_int _ _ _ _).pos_part

variable (d : Finset Direction)

theorem paired_fee (hp : 1/2 < p) (hq : p < 1) (u : Direction) (k : Pattern d)
    (hz : pole ∈ d) (hu : ∀ a, steer hp hq u a ∈ d) (j : Bool) :
    payload ((toProbes d).bornMass hp hq u) (k,j) =
      if j = answer d k pole then weight d k (topFee p u) / 2
      else weight d k (remainder p u) / 2 := by
  let P := toProbes d
  have h : |P.L k pole| = P.L k pole * sign (answer d k pole) := project_self d k pole hz
  rw [payload,Probes.density_split]
  have help : 0 ≤ bias p * |P.L k pole| := mul_nonneg (bias_pos hp).le (abs_nonneg _)
  have he : weight d k (topFee p u) = weight d k (remainder p u) + 2*bias p*|P.L k pole| := by
    unfold topFee
    erw [weight_add d k (remainder_int p u) ((int_charge pole).abs.const_mul _),
      weight_mul,weight_abs d k _ hz]
  simp only [he,weight_remainder d hp hq k u hz hu, P] at *
  split
  · rename_i hj
    have h₀ : sign j * bias p * (toProbes d).L k pole = bias p * |(toProbes d).L k pole| := by
      rw [hj,h]
      ring
    rw [h₀,max_eq_left help]
    ring
  · rename_i hj
    have h₀ : sign j * bias p * (toProbes d).L k pole = -(bias p * |(toProbes d).L k pole|) := by
      rw [h]
      cases ha : answer d k pole <;> cases j <;> simp [ha,sign] at hj ⊢
    rw [h₀,max_eq_right (neg_nonpos.mpr help),zero_add]

#print axioms paired_fee
end
end N18.Radial
