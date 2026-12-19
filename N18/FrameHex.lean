import N18.Frames
import N18.Rotation
import N18.Quintic

/-! # A hexagon on a circle of latitude -/
namespace N18.Frames
open N18.Radial
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def node (t h k : ℝ) := h • vec first + k • vec second + t • vec pole

theorem read_node (w : E) (t h k : ℝ) :
    ⟪node t h k,w⟫_ℝ = t * lin pole w + h * lin first w + k * lin second w := by
  simp only [node,lin,inner_add_left,real_inner_smul_left]
  ring

theorem node_norm (t h k : ℝ) (he : h^2+k^2=1-t^2) : ‖node t h k‖ = 1 := by
  have hx : ‖node t h k‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [node,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner, dot,first,second,pole]
    linarith only [he]
  nlinarith only [hx,norm_nonneg (node t h k)]

theorem node_pole (t h k : ℝ) : ⟪node t h k,vec pole⟫_ℝ = t := by
  simp [read_node,lin,vec_inner,vec_norm,pole,first,second,dot]

def zon (q x : E) := zonal (‖q‖^2) ⟪x,q⟫_ℝ

theorem zon_cont (q : E) : Continuous (zon q) := by
  unfold zon zonal
  fun_prop

theorem read_zon (R : Frame) (q x : E) :
    zon q (pull R x) = zonal (‖R q‖^2) ⟪x,R q⟫_ℝ := by
  rw [zon,pull,R.norm_map,← R.inner_map_map (R.symm x) q,R.apply_symm_apply]

theorem six_nodes (R : Frame) (q : E) (t h k : ℝ) (hh : h^2 = 1-t^2) (hk : k^2=3*h^2) :
    zon q (pull R (node t h 0)) + zon q (pull R (node t (-h) 0)) +
      (zon q (pull R (node t (h/2) (k/2))) + zon q (pull R (node t (-(h/2)) (-(k/2))))) +
      (zon q (pull R (node t (h/2) (-(k/2)))) + zon q (pull R (node t (-(h/2)) (k/2)))) =
        6*(zonal 1 t * zon q (pull R (vec pole))) := by
  have hd : (h*lin first (R q))^2 + (k*lin second (R q))^2/3 =
      (1-t^2)*(‖R q‖^2-lin pole (R q)^2) := by
    rw [mul_pow,mul_pow,hk,hh,← lin_square]
    ring
  have he := hex_identity _ _ _ _ _ hd
  simp only [read_zon,read_node]
  rw [show ⟪vec pole,R q⟫_ℝ = _ from (rfl : ⟪vec pole,R q⟫_ℝ = lin pole (R q))]
  ring_nf at he ⊢
  exact he

#print axioms six_nodes
end
end N18.Frames
