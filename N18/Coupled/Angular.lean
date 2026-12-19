import N18.Coupled.Prefix

/-! # Paired positive parts at two opposite longitudes -/
namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate Finset
noncomputable section

def part (H V x : ℝ) := max (max |x| H - V) 0
def pairPart (H V X Y : ℝ) := part H V (X+Y) + part H V (X-Y)

theorem part_eq (H V x : ℝ) (hh : 0 ≤ H) :
    part H V x = max (H-V) 0 + max (x-max H V) 0 + max (-x-max H V) 0 := by
  have h0 := hh.trans (le_max_left H V)
  have hc : part H V x = max (H-V) 0 + max (|x|-max H V) 0 := by
    unfold part
    rcases le_total H V with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),zero_add]
      rcases le_total H |x| with he|he
      · rw [max_eq_left he]
      · rw [max_eq_right he,max_eq_right (sub_nonpos.mpr h),
             max_eq_right (sub_nonpos.mpr (he.trans h))]
    · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      rcases le_total H |x| with he|he
      · rw [max_eq_left he,max_eq_left (sub_nonneg.mpr (h.trans he)),
             max_eq_left (sub_nonneg.mpr he)]
        ring
      · rw [max_eq_right he,max_eq_left (sub_nonneg.mpr h),
             max_eq_right (sub_nonpos.mpr he),add_zero]
  rw [hc]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,max_eq_right (show -x-max H V ≤ 0 by linarith),add_zero]
  · rw [abs_of_nonpos hx,max_eq_right (show x-max H V ≤ 0 by linarith),add_zero]

theorem fork (d y : ℝ) (hy : 0 ≤ y) :
    max (d+y) 0 + max (d-y) 0 = 2 * max d 0 + max (y-|d|) 0 := by
  rcases le_total d 0 with h|h
  · rw [max_eq_right h,abs_of_nonpos h,max_eq_right (show d-y ≤ 0 by linarith),
        sub_neg_eq_add,add_comm y]
    ring
  · rw [max_eq_left h,abs_of_nonneg h,max_eq_left (add_nonneg h hy)]
    rcases le_total d y with he|he
    · rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)]
      ring

theorem pairPart_eq {H X Y : ℝ} (hh : 0 ≤ H) (hx : 0 ≤ X) (hy : 0 ≤ Y) (V : ℝ) :
    pairPart H V X Y = 2 * (max (H-V) 0 + max (X-max H V) 0) +
    max (Y-|X-max H V|) 0 + max (Y-(X+max H V)) 0 := by
  have h0 := hh.trans (le_max_left H V)
  rw [pairPart,part_eq H V _ hh,part_eq H V _ hh,
      max_eq_right (show -(X+Y)-max H V ≤ 0 by linarith),
      show X+Y-max H V=X-max H V+Y by ring,show X-Y-max H V=X-max H V-Y by ring,
      show -(X-Y)-max H V=Y-(X+max H V) by ring]
  linarith only [fork (X-max H V) Y hy]

/-- Use a recursor returning a function so that different queries can
share the decision tree without sharing their input parameters. -/
def Tree.run (t : Tree) : ℕ → ℕ → ℕ :=
  Tree.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun s k B V => B*s - V*k)
    (fun y _ _ f g B V => bif Nat.ble (B*y) V then f B V else g B V) t

theorem Tree.run_eq (t : Tree) (B V : ℕ) : t.run B V = t.query B V := by
  induction t with
  | leaf s k => rfl
  | split y a b ha hb =>
    change (bif Nat.ble (B*y) V then a.run B V else b.run B V) = _
    rw [ha,hb,query]
    by_cases h : B*y ≤ V
    · rw [Nat.ble_eq_true_of_le h,if_neg (not_lt.mpr h)]; rfl
    · have e : Nat.ble (B*y) V = false := by simp [← Bool.not_eq_true,h]
      rw [e,if_pos (lt_of_not_ge h)]; rfl

/-- The threshold is encoded as the signed difference V-W. -/
def Rule.total (r : Rule) (H V W X B : ℕ) :=
  let T := H + (V-(H+W))
  2*r.angles.n*((H+W-V)+(X-T)) +
    r.tree.run B (Quadrature.Exact.dist X T) + r.tree.run B (X+T)

theorem Rule.total_eq (r : Rule) (H V W X B : ℕ) :
    (r.total H V W X B:ℝ) = ∑ i ∈ range r.angles.n,
    pairPart H ((V:ℝ)-W) X ((B:ℝ)*r.angles.y i) := by
  let T := H + (V-(H+W))
  have ht : (T:ℝ) = max (H:ℝ) ((V:ℝ)-W) := by
    rw [show T=H+(V-(H+W)) by rfl,Nat.cast_add,cast_sub,Nat.cast_add]
    rcases le_total (H:ℝ) ((V:ℝ)-W) with h|h
    · rw [max_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h,max_eq_right (by linarith)]
      ring
  have eq (i : ℕ) : pairPart H ((V:ℝ)-W) X ((B:ℝ)*r.angles.y i) =
      (2:ℝ)*((↑(H+W-V:ℕ):ℝ)+↑(X-T:ℕ)) +
      ↑(B*r.angles.y i-Quadrature.Exact.dist X T:ℕ) + ↑(B*r.angles.y i-(X+T):ℕ) := by
    rw [pairPart_eq (by positivity) (by positivity) (by positivity)]
    simp only [cast_sub,Nat.cast_add,Nat.cast_mul,cast_dist,ht]
    rw [show (H:ℝ)+(W:ℝ)-V=H-(V-W) by ring]
  simp only [eq,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Rule.total,
    Tree.run_eq,r.query_eq,Nat.cast_add,Nat.cast_sum]
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem part_scale {r : ℝ} (hr : 0 ≤ r) (H V T : ℝ) :
    part (r*H) (r*V) (r*T) = r*part H V T := by
  simp only [part,abs_mul,abs_of_nonneg hr,mul_max_of_nonneg _ _ hr,mul_sub,mul_zero]

theorem pair_scale {r : ℝ} (hr : 0 ≤ r) (H V X Y : ℝ) :
    pairPart (r*H) (r*V) (r*X) (r*Y) = r*pairPart H V X Y := by
  rw [pairPart,pairPart,← mul_add,← mul_sub,part_scale hr,part_scale hr,mul_add]

#print axioms Rule.total_eq
end
end N18.Coupled



