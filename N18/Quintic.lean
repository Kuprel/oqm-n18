import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! # The degree-five Legendre polynomial and a six-point circle average -/
namespace N18.Frames
noncomputable section

def zonal (s u : ℝ) := (63*u^5 - 70*s*u^3 + 15*s^2*u)/8

def fifth (x y : ℝ) := x^5 - 10*x^3*y^2 + 5*x*y^4

theorem fifth_zonal (x y : ℝ) :
    fifth x y = (60*zonal 1 x - 20*(zonal 2 (x+y)+zonal 2 (x-y)) +
      2*(zonal 5 (x+2*y)+zonal 5 (x-2*y)))/189 := by
  unfold fifth zonal
  ring

def evenHalf (s x v : ℝ) :=
  (63*(x^5+10*x^3*v+5*x*v^2)-70*s*(x^3+3*x*v)+15*s^2*x)/8

theorem zonal_pair (s x y : ℝ) :
    zonal s (x+y) + zonal s (x-y) = 2*evenHalf s x (y^2) := by
  unfold zonal evenHalf
  ring

def circleMean (s x v : ℝ) :=
  (63*(x^5+5*x^3*v+15/8*x*v^2)-70*s*(x^3+3/2*x*v)+15*s^2*x)/8

theorem three_even (s x a b : ℝ) :
    evenHalf s x (a^2) + evenHalf s x (((a+b)/2)^2) +
      evenHalf s x (((a-b)/2)^2) = 3*circleMean s x (a^2+b^2/3) := by
  unfold evenHalf circleMean
  ring

theorem zonal_average (s x a b : ℝ) :
    zonal s (x+a) + zonal s (x-a) + (zonal s (x+(a+b)/2) + zonal s (x-(a+b)/2)) +
      (zonal s (x+(a-b)/2) + zonal s (x-(a-b)/2)) =
        6*circleMean s x (a^2+b^2/3) := by
  rw [zonal_pair,zonal_pair,zonal_pair]
  linarith only [three_even s x a b]

theorem mean_zonal (s t z : ℝ) :
    circleMean s (t*z) ((1-t^2)*(s-z^2)) = zonal 1 t * zonal s z := by
  unfold circleMean zonal
  ring

theorem hex_identity (s t z a b : ℝ) (h : a^2+b^2/3 = (1-t^2)*(s-z^2)) :
    zonal s (t*z+a) + zonal s (t*z-a) +
      (zonal s (t*z+(a+b)/2) + zonal s (t*z-(a+b)/2)) +
      (zonal s (t*z+(a-b)/2) + zonal s (t*z-(a-b)/2)) =
      6*(zonal 1 t * zonal s z) := by
  rw [zonal_average,h,mean_zonal]

#print axioms hex_identity
end
end N18.Frames
