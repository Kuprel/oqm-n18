import N18.Coupled.Positive

/-! # Integrate the four functions over the finite response cells -/
namespace N18.Coupled
open Radial MeasureTheory
open scoped Classical
noncomputable section
variable (d : Finset Direction)

def top (f : ℝ → ℝ → ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (lift f) i else 0
def bot (f : ℝ → ℝ → ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then 0 else halfWeight d (lift f) i

def draw (c : ℝ) (i : (toProbes d).Label) :=
  if i.2 = answer d i.1 pole then halfWeight d (lift (N c)) i else halfWeight d (lift (S c)) i

theorem top_sum {f : ℝ → ℝ → ℝ} {m : ℝ} (hf : Mean f m) :
    ∑ i, top d f i = m := by
  have he (k : Pattern d) :
      ∑ a : Bool, top d f (k,a) = weight d k (lift f) / 2 := by
    cases h : answer d k pole <;> simp [top,halfWeight,h]
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
  erw [← Finset.sum_div,weight_total d hf.int,hf.totalEq]
  field_simp [(total_pos pole).ne']

theorem bot_sum {f : ℝ → ℝ → ℝ} {m : ℝ} (hf : Mean f m) :
    ∑ i, bot d f i = m := by
  have he (k : Pattern d) :
      ∑ a : Bool, bot d f (k,a) = weight d k (lift f) / 2 := by
    cases h : answer d k pole <;> simp [bot,halfWeight,h]
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => he k) ?_
  erw [← Finset.sum_div,weight_total d hf.int,hf.totalEq]
  field_simp [(total_pos pole).ne']

theorem draw_sum (c : ℝ) : ∑ i, draw d c i = 1 := by
  have he (i) : draw d c i = top d (N c) i + bot d (S c) i := by
    unfold draw top bot
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, top_sum d (meanN c),bot_sum d (meanS c)]
  ring

theorem first_pos (i : (toProbes d).Label) : 0 ≤ top d Q i := by
  unfold top
  split
  · exact div_nonneg (weight_nonneg d _
      (fun x => Q_nonneg (abs_nonneg _) (abs_charge_le pole x))) (by norm_num)
  · exact le_rfl

theorem first_bounds (i : (toProbes d).Label) :
    -(1/4)*top d Q i ≤ top d F i ∧ top d F i ≤ top d Q i := by
  have hb (x : E) : -(1/4)*lift Q x ≤ lift F x ∧ lift F x ≤ lift Q x :=
    F_bounds (abs_nonneg _) (abs_charge_le pole x)
  unfold top halfWeight
  split
  · have lo := weight_le d i.1 (meanQ.int.const_mul (-(1/4))) meanF.int (fun x => (hb x).1)
    erw [weight_mul d i.1 (-(1/4)) (lift Q)] at lo
    have hi := weight_le d i.1 meanF.int meanQ.int (fun x => (hb x).2)
    constructor <;> linarith
  · simp

theorem draw_bounds {c : ℝ} (hc : 0.2 ≤ c) (hu : c ≤ 1/4)
    (i : (toProbes d).Label) :
    0 ≤ draw d c i + bot d H i ∧ 0 ≤ draw d c i - (1/4)*bot d H i := by
  have hb (x : E) : 0 ≤ lift (S c) x + lift H x ∧ 0 ≤ lift (S c) x - (1/4)*lift H x :=
    S_bounds hu (abs_nonneg _) (abs_charge_le pole x)
  unfold draw bot halfWeight
  split
  · have h : 0 ≤ weight d i.1 (lift (N c)) :=
      weight_nonneg d _ (fun x => N_nonneg hc (abs_nonneg _))
    constructor <;> linarith
  · have l := weight_nonneg d i.1 (fun x => (hb x).1)
    have u := weight_nonneg d i.1 (fun x => (hb x).2)
    erw [weight_add d i.1 (meanS c).int meanH.int] at l
    erw [weight_sub d i.1 (meanS c).int (meanH.int.const_mul (1/4)),weight_mul] at u
    constructor <;> linarith

#print axioms draw_bounds
end
end N18.Coupled

