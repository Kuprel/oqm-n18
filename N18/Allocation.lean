import N18.Reserve

/-!
# Using the steering decomposition under an integral
-/
namespace N18.Radial
open MeasureTheory
noncomputable section
variable {p : ℝ}

theorem steer_charge (hp : 1/2 < p) (hq : p < 1) (u : Direction) (a : Bool) (x : E) :
    prior p u a * |charge (steer hp hq u a) x| =
      |bias p * charge pole x + sign a * amp p u x| / 2 := by
  have hp0 : 0 ≤ prior p u a := div_nonneg (den_pos hp hq _ _).le (by norm_num)
  have he : prior p u a * charge (steer hp hq u a) x =
      (bias p * charge pole x + sign a * amp p u x)/2 := by
    rw [linear_charge (steer hp hq u a)]
    simp only [prior,steer,amp]
    field_simp [(den_pos hp hq u a).ne']
    ring
  rw [← abs_of_nonneg hp0,← abs_mul,he,abs_div]
  norm_num

theorem remainder_eq (hp : 1/2 < p) (hq : p < 1) (u : Direction) (x : E) :
    remainder p u x =
      prior p u true * |charge (steer hp hq u true) x| +
      prior p u false * |charge (steer hp hq u false) x| -
      bias p * |charge pole x| := by
  rw [remainder,steer_charge hp hq,steer_charge hp hq]
  have e (a b : ℝ) :
      max (|b| - |a|) 0 = |a+b|/2 + |a-b|/2 - |a| := by
    simp only [max_def,abs_eq_max_neg]
    split_ifs <;> linarith
  have he : |bias p * charge pole x| = bias p * |charge pole x| := by
    rw [abs_mul,abs_of_pos (bias_pos hp)]
  simpa only [he, sign, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul,
    sub_eq_add_neg] using e (bias p * charge pole x) (amp p u x)

def chunk (p : ℝ) (u v : Direction) (x : E) := |charge v x| * defect p u x

def score (p : ℝ) (u v : Direction) :=
  (4 * scale p ^ 2 + bias p^2 * (1 + v.z^2) -
    (sizeSq p u + along p u v ^ 2)) / (8 * scale p ^ 2)

theorem chunk_integral (hp : 1/2 < p) (hq : p < 1) (u v : Direction) :
    Integrable (chunk p u v) ∧ ∫ x, chunk p u v x = total pole * score p u v := by
  obtain ⟨w,k,hk,hs,ha⟩ := normalize_along hp hq u
  let f (x : E) := |charge v x| * scale p ^ 2 + bias p^2 * axialTerm v pole x
  have hf : Integrable f :=
    ((int_charge v).abs.mul_const _).add ((axialTerm_int v pole).const_mul _)
  have h : chunk p u v =
      fun x => (f x - k^2 * axialTerm v w x)/(2 * scale p ^ 2) := by
    funext x
    simp only [chunk,defect,capSq,reading,hs,height,f,axialTerm,momentTerm,charge,abs_mul,
      abs_of_nonneg (radial_nonneg _)]
    ring
  rw [h]
  refine ⟨(hf.sub ((axialTerm_int v w).const_mul _)).div_const _,?_⟩
  have hmain : ∫ x, f x = total v * scale p ^ 2 + bias p^2 * J v pole := by
    unfold f
    rw [integral_add ((int_charge v).abs.mul_const _) ((axialTerm_int v pole).const_mul _),
      integral_mul_const,integral_const_mul]
    rfl
  rw [integral_div,integral_sub hf ((axialTerm_int v w).const_mul _),integral_const_mul,hmain]
  have hj : (∫ x, axialTerm v w x) = J v w := rfl
  rw [hj,mixed_moment,mixed_moment,total_eq v pole,score,ha,← hk]
  rw [show dot pole v = v.z by simp [dot,pole]]
  ring

theorem reserve_integral (hp : 1/2 < p) (hq : p < 1) (u : Direction) :
    Integrable (reserve p u) ∧ ∫ x, reserve p u x =
      total pole * (prior p u true * score p u (steer hp hq u true) +
        prior p u false * score p u (steer hp hq u false) - bias p * score p u pole) := by
  have h : reserve p u = fun x =>
      prior p u true * chunk p u (steer hp hq u true) x +
      prior p u false * chunk p u (steer hp hq u false) x -
      bias p * chunk p u pole x := by
    funext x
    rw [reserve,remainder_eq hp hq]
    unfold chunk
    ring
  rw [h]
  have hi := chunk_integral hp hq u
  have ha := (hi (steer hp hq u true)).1.const_mul (prior p u true)
  have hb := (hi (steer hp hq u false)).1.const_mul (prior p u false)
  have hc := (hi pole).1.const_mul (bias p)
  have hab : Integrable (fun x => prior p u true * chunk p u (steer hp hq u true) x +
      prior p u false * chunk p u (steer hp hq u false) x) := ha.add hb
  refine ⟨hab.sub hc,?_⟩
  rw [integral_sub hab hc,integral_add ha hb,integral_const_mul,integral_const_mul,
    integral_const_mul,(hi _).2,(hi _).2,(hi _).2]
  ring

#print axioms reserve_integral
end
end N18.Radial
