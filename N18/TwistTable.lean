import N18.TwistCells

namespace N18.Frames
open N18.Radial MeasureTheory Set
open scoped RealInnerProductSpace Classical
noncomputable section

variable (D : Finset Direction) (d : Blend)

def amount (k : Pattern D) (u : Direction) :=
  (d.wt * lump D d.lo k u + (1-d.wt)*lump D d.hi k u) / d.normFactor

def chance (k : Pattern D) :=
  d.wt * block D d.lo k (fun _ => 1) + (1-d.wt)*block D d.hi k (fun _ => 1)

theorem chance_sum : ∑ k, chance D d k = 1 := by
  unfold chance
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    block_sum _ _ _ (integrable_const _), block_sum _ _ _ (integrable_const _)]
  simp [integral_const]

theorem chance_nonneg (k : Pattern D) : 0 ≤ chance D d k := by
  have h (a : ℝ) : 0 ≤ block D a k (fun _ => 1) := by
    apply integral_nonneg
    exact indicator_nonneg (fun _ _ => zero_le_one)
  exact add_nonneg (mul_nonneg d.prob.1 (h _))
    (mul_nonneg (sub_nonneg.mpr d.prob.2) (h _))

theorem Blend.factor_pos : 0 < d.normFactor := lt_of_lt_of_le (by norm_num) d.floor

theorem lump_bound (a : ℝ) (ha : |a| ≤ 1/2) (k : Pattern D) (u : Direction) :
    |lump D a k u| ≤ (183/200) * block D a k (fun _ => 1) := by
  have h := ((continuous_integrable (field_cont a u)).indicator (region_meas D a k)).abs
  unfold lump block
  rw [← integral_const_mul]
  refine le_trans (abs_integral_le_integral_abs) (integral_mono h
    (((integrable_const _).indicator (region_meas D a k)).const_mul _) ?_)
  intro R
  by_cases hr : R ∈ region D a k <;> simp [hr,field_abs _ ha]

theorem amount_bound (k : Pattern D) (u : Direction) :
    |amount D d k u| ≤ (93/50)*chance D d k := by
  have hlo := lump_bound D d.lo (by rw [abs_of_nonneg d.lower]; exact d.order.trans d.upper) k u
  have hhi := lump_bound D d.hi (by rw [abs_of_nonneg (d.lower.trans d.order)]; exact d.upper) k u
  rw [amount,abs_div,abs_of_pos d.factor_pos,div_le_iff₀ d.factor_pos]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_nonneg d.prob.1,abs_of_nonneg (sub_nonneg.mpr d.prob.2)]
  have hf := mul_le_mul_of_nonneg_left d.floor (chance_nonneg D d k)
  have hn := chance_nonneg D d k
  unfold chance at *
  linarith only [mul_le_mul_of_nonneg_left hlo d.prob.1,
    mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr d.prob.2), hf,hn]

theorem amount_moment (u v : Direction) (hv : v ∈ D) :
    ∑ k, amount D d k u * sign (answer D k v) = dot u v := by
  unfold amount
  simp_rw [div_mul_eq_mul_div,add_mul,mul_assoc]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    lump_moment _ _ _ _ hv,lump_moment _ _ _ _ hv,
    d.correlation (vec_norm _) (vec_norm _),vec_inner,mul_div_cancel_right₀ _ d.factor_pos.ne']

theorem amount_mass (u : Direction) (hu : u ∈ D) : ∑ k, |amount D d k u| = 1 := by
  have he (k : Pattern D) :
      |amount D d k u| = amount D d k u * sign (answer D k u) := by
    have ht : 0 ≤ amount D d k u * sign (answer D k u) := by
      rw [amount,div_mul_eq_mul_div,add_mul,mul_assoc,mul_assoc,
        ← lump_abs D d.lo k u hu, ← lump_abs D d.hi k u hu]
      exact div_nonneg (add_nonneg (mul_nonneg d.prob.1 (abs_nonneg _))
        (mul_nonneg (sub_nonneg.mpr d.prob.2) (abs_nonneg _))) d.factor_pos.le
    cases h : answer D k u <;> simp [h,sign] at ht ⊢ <;> exact ht
  simp_rw [he]
  rw [amount_moment _ _ _ _ hu,dot_self]

#print axioms amount_mass
#print axioms amount_bound
end
end N18.Frames
