import N18.Coupled.Bill
import N18.Coupled.Angular

/-! # Integer ordinates for the coupled law

Signed differences are represented by two naturals. The five functions
use scale 10^36. Their arguments use denominator D = 10^6. Combining
them with the cut and supporting coefficients gives scale 10^42.
-/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section

structure Count where
  pos : ℕ
  neg : ℕ

namespace Count

def val (u : Count) : ℝ := (u.pos:ℝ) - u.neg
def unit (u : Count) : ℝ := read D u.pos - read D u.neg
def add (x y : Count) : Count := ⟨x.pos+y.pos,x.neg+y.neg⟩
def times (k : ℕ) (x : Count) : Count := ⟨k*x.pos,k*x.neg⟩
def mul (x y : Count) : Count :=
  ⟨x.pos*y.pos+x.neg*y.neg,x.pos*y.neg+x.neg*y.pos⟩

theorem plus (x y : Count) : (x.add y).val = x.val+y.val := by
  simp only [add,val,Nat.cast_add]; ring
theorem scale (k : ℕ) (x : Count) : (x.times k).val = k*x.val := by
  simp only [times,val,Nat.cast_mul]; ring
theorem prod (x y : Count) : (x.mul y).val = x.val*y.val := by
  simp only [mul,val,Nat.cast_add,Nat.cast_mul]; ring
theorem val_eq (x : Count) : x.val = (D:ℝ)*x.unit := by
  rw [unit,mul_sub,read_mul (by decide),read_mul (by decide),val]

def bump (z k : ℕ) := z-k

def scaledQ (z : ℕ) : Count :=
  ⟨4515052480000000000000000000000*z,4220000000000000000000000000000*(bump z 228000)⟩
def scaledF (z : ℕ) : Count :=
  ⟨4514022842364427812074444800000*z + 32687580928456000000000000000000*(bump z 327000),
   4219037647770128547200000000000*(bump z 228000) + 33056101475976000000000000000000*(bump z 287000)⟩
def scaledN (c z : ℕ) : Count :=
  ⟨431*10^28*(228000+(bump z 228000))+c*z*10^24,451*10^28*z⟩
def scaledS (c z : ℕ) : Count :=
  ⟨10^36+9620416*10^21*(z+2*(bump z 500000)),19240832*10^27+c*z*10^24⟩
def scaledH (z : ℕ) : Count :=
  ⟨72*10^34 + 10^27*(6325*(bump z 200000)+1685*(bump z 800000)),
   10^27*(4350*z+2875*(bump z 400000)+1065*(bump z 600000))⟩
def extra (z : ℕ) : ℕ :=
  20*(bump z 228000)+60*(bump z 287000)+60*(bump z 327000)+(bump z 500000)+
    10*((bump z 200000)+(bump z 400000)+(bump z 600000)+(bump z 800000))

theorem ramp (z k : ℕ) : ((bump z k:ℕ):ℝ) = 1000000*kink (read D k) 1 (read D z) := by
  have e : (0:ℝ) ≤ 1000000 := by norm_num
  rw [bump,cast_sub,kink,mul_one,mul_max_of_nonneg _ _ e,mul_sub,mul_zero]
  change _ = max ((D:ℝ)*read D z-D*read D k) _
  rw [read_mul (by decide),read_mul (by decide)]

theorem scaledQ_eq (z : ℕ) : (scaledQ z).val = 10^36*Q 1 (read D z) := by
  simp only [val,scaledQ,Nat.cast_mul,Nat.cast_ofNat,ramp,Q]
  norm_num [Exact.read,D]
  ring

theorem scaledF_eq (z : ℕ) : (scaledF z).val = 10^36*F 1 (read D z) := by
  simp only [val,scaledF,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,ramp,F,Q]
  norm_num [Exact.read,D]
  ring

theorem scaledN_eq (c z : ℕ) : (scaledN c z).val = 10^36*N (read D c) 1 (read D z) := by
  simp only [val,scaledN,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,ramp,N]
  norm_num [Exact.read,D]
  ring

theorem scaledS_eq (c z : ℕ) : (scaledS c z).val = 10^36*S (read D c) 1 (read D z) := by
  simp only [val,scaledS,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,ramp,S]
  norm_num [Exact.read,D]
  ring

theorem scaledH_eq (z : ℕ) : (scaledH z).val = 10^36*H 1 (read D z) := by
  simp only [val,scaledH,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,ramp,H]
  norm_num [Exact.read,D]
  ring

theorem extra_eq (z : ℕ) : (extra z:ℝ) = 1000000*penalty 1 (read D z) := by
  simp only [extra,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,ramp,penalty,penN,penS,PN,PF,PH]
  norm_num [Exact.read,D]
  ring

def bill (c a : ℕ) (v : Count) (b : ℕ) (g : Count) :=
  Bill.mk (read D c) (read D a) v.unit (read D b) g.unit

def height (c z : ℕ) : ℕ := c*z*10^30

def north (c a b : ℕ) (g : Count) (z : ℕ) : Count :=
  (((scaledN c z).times a).add ((scaledQ z).times b)).add
     ((g.mul (scaledF z)).add ⟨0,height c z⟩)

def south (c a : ℕ) (v : Count) (z : ℕ) : Count :=
  ((scaledS c z).times a).add ((v.mul (scaledH z)).add ⟨height c z,0⟩)

theorem height_eq (c z : ℕ) : (height c z:ℝ) = 10^42*(read D c*read D z) := by
  norm_num [height,Exact.read,D]
  ring

theorem north_eq (c a : ℕ) (v : Count) (b : ℕ) (g : Count) (z : ℕ) :
    (north c a b g z).val = 10^42*(bill c a v b g).north 1 (read D z) := by
  simp only [north,plus,scale,prod,scaledN_eq,scaledQ_eq,scaledF_eq,
    show val ⟨0,height c z⟩ = -(10^42*(read D c*read D z)) by simp [val,height_eq],
    bill,Bill.north,val_eq g]
  rw [← read_mul (show 0 < D by decide) a,← read_mul (show 0 < D by decide) b]
  norm_num [D]
  ring

theorem south_eq (c a : ℕ) (v : Count) (b : ℕ) (g : Count) (z : ℕ) :
    (south c a v z).val = 10^42*(bill c a v b g).south 1 (read D z) := by
  simp only [south,plus,scale,prod,scaledS_eq,scaledH_eq,
    show val ⟨height c z,0⟩ = 10^42*(read D c*read D z) by simp [val,height_eq],
    bill,Bill.south,val_eq v]
  rw [← read_mul (show 0 < D by decide) a]
  norm_num [D]
  ring

#print axioms north_eq
#print axioms south_eq
end Count
end
end N18.Coupled



