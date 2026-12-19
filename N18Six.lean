import Std

/-!
Exact shared-randomness certificate for a finite menu at p = 4/5.
The theorem checks the probabilities as explicit integers. All coordinates
in the menu are multiplied by 5. Alice sends the selected message bit.
This file addresses six settings on each side, not all projectors.
-/
namespace N18.Six
structure Axis where
  x : Int
  y : Int
  z : Int

def alice : Fin 6 → Axis
  | 0 => ⟨0,0,5⟩
  | 1 => ⟨5,0,0⟩
  | 2 => ⟨0,5,0⟩
  | 3 => ⟨3,4,0⟩
  | 4 => ⟨0,3,4⟩
  | _ => ⟨3,0,4⟩

def bob : Fin 6 → Axis
  | 0 => ⟨3,0,4⟩
  | 1 => ⟨-3,0,4⟩
  | 2 => ⟨0,3,4⟩
  | 3 => ⟨0,-3,4⟩
  | 4 => ⟨3,4,0⟩
  | _ => ⟨-3,4,0⟩

def lenSq (v : Axis) : Int := v.x^2 + v.y^2 + v.z^2

def sign (a : Bool) : Int := if a then 1 else -1

/-- Numerator with denominator 500. For each direction the outcome
projector has diagonal 5 ± a·z, off-diagonal a·(x - iy), all divided by 10.
The state is (2|00⟩+|11⟩)/√5. The combined cross terms have factor 4. -/
def born (i j : Fin 6) (a b : Bool) : Int :=
  let u := alice i
  let v := bob j
  let s := sign a
  let t := sign b
  4*(5+s*u.z)*(5+t*v.z) + (5-s*u.z)*(5-t*v.z) + 4*s*t*(u.x*v.x-u.y*v.y)

structure Policy where
  weight : Nat
  outputA : Nat
  message : Nat
  outputB0 : Nat
  outputB1 : Nat

def bit (w : Nat) (i : Fin 6) : Bool := (w >>> i.val) % 2 == 1

def outcome (r : Policy) (i j : Fin 6) : Bool × Bool :=
  let m := bit r.message i
  (bit r.outputA i, bit (if m then r.outputB1 else r.outputB0) j)

def denominator : Nat := 2519225948000
def table : List Policy := [
  ⟨8905769313, 29, 47, 14, 11⟩,
  ⟨48764103488, 63, 55, 57, 27⟩,
  ⟨8627997433, 61, 6, 43, 47⟩,
  ⟨15645213333, 53, 59, 5, 63⟩,
  ⟨16611703561, 28, 41, 42, 40⟩,
  ⟨160814290042, 21, 20, 46, 47⟩,
  ⟨18711592769, 43, 35, 55, 27⟩,
  ⟨1617480530, 63, 26, 27, 7⟩,
  ⟨24666573607, 51, 50, 55, 31⟩,
  ⟨3627328863, 59, 57, 61, 15⟩,
  ⟨217467738737, 51, 13, 31, 63⟩,
  ⟨7310199774, 50, 62, 32, 31⟩,
  ⟨120128402047, 63, 59, 10, 15⟩,
  ⟨101868136837, 63, 51, 8, 15⟩,
  ⟨80528500625, 51, 59, 62, 31⟩,
  ⟨285593507165, 49, 51, 55, 47⟩,
  ⟨117420992704, 59, 57, 21, 15⟩,
  ⟨8743758586, 51, 45, 27, 39⟩,
  ⟨15645213333, 14, 12, 48, 13⟩,
  ⟨7504751748, 4, 14, 48, 12⟩,
  ⟨20428217204, 46, 12, 49, 9⟩,
  ⟨1777851101, 4, 6, 48, 14⟩,
  ⟨50384518960, 14, 14, 50, 9⟩,
  ⟨7740386531, 36, 6, 52, 14⟩,
  ⟨28947072716, 46, 12, 49, 15⟩,
  ⟨127772384365, 47, 12, 53, 15⟩,
  ⟨9547046147, 14, 12, 48, 1⟩,
  ⟨1009229040, 28, 29, 34, 9⟩,
  ⟨2687340121, 20, 42, 8, 34⟩,
  ⟨1018246204, 21, 13, 34, 15⟩,
  ⟨14106794334, 25, 13, 34, 23⟩,
  ⟨20496060324, 9, 13, 50, 31⟩,
  ⟨67396288184, 59, 37, 25, 31⟩,
  ⟨81188491010, 21, 21, 34, 11⟩,
  ⟨26161631062, 20, 34, 12, 34⟩,
  ⟨59112781227, 57, 39, 25, 63⟩,
  ⟨60347056447, 16, 30, 0, 46⟩,
  ⟨3387141944, 16, 30, 0, 47⟩,
  ⟨23262121489, 16, 62, 0, 38⟩,
  ⟨14969079292, 57, 43, 44, 31⟩,
  ⟨5341424507, 58, 42, 32, 25⟩,
  ⟨35146280403, 61, 41, 14, 29⟩,
  ⟨18172888587, 16, 30, 16, 46⟩,
  ⟨11893396946, 24, 26, 36, 15⟩,
  ⟨50052561887, 57, 43, 45, 31⟩,
  ⟨15557534965, 45, 15, 60, 11⟩,
  ⟨17687507732, 8, 52, 0, 52⟩,
  ⟨6499729139, 45, 15, 56, 11⟩,
  ⟨3437967987, 33, 11, 60, 7⟩,
  ⟨12317883527, 61, 53, 3, 63⟩,
  ⟨5786732374, 44, 46, 16, 43⟩,
  ⟨8173752059, 14, 46, 16, 13⟩,
  ⟨28266545692, 14, 46, 16, 9⟩,
  ⟨3958274653, 12, 46, 16, 42⟩,
  ⟨39527529213, 37, 37, 54, 31⟩,
  ⟨23500893122, 42, 46, 16, 61⟩,
  ⟨15967484332, 44, 46, 16, 15⟩,
  ⟨67269728714, 37, 37, 38, 15⟩,
  ⟨4755692575, 37, 37, 54, 15⟩,
  ⟨7673882856, 37, 37, 38, 63⟩,
  ⟨10939570874, 55, 17, 45, 31⟩,
  ⟨17911329909, 35, 42, 54, 61⟩,
  ⟨19850834973, 34, 58, 32, 61⟩,
  ⟨38619411072, 35, 43, 52, 61⟩,
  ⟨6120966241, 34, 30, 48, 37⟩,
  ⟨4589104421, 34, 42, 36, 61⟩,
  ⟨4899267052, 1, 24, 54, 53⟩,
  ⟨38229906637, 28, 30, 32, 27⟩,
  ⟨3914615176, 60, 58, 8, 27⟩,
  ⟨5989482201, 41, 11, 52, 30⟩,
  ⟨25323591654, 63, 25, 25, 31⟩,
  ⟨12232805616, 61, 13, 27, 15⟩,
  ⟨9639380970, 28, 30, 0, 27⟩,
  ⟨11923706636, 61, 62, 62, 27⟩,
  ⟨4924268991, 61, 31, 51, 31⟩,
  ⟨9222569972, 29, 31, 2, 31⟩,
  ⟨4398421292, 57, 27, 53, 31⟩,
  ⟨11665377193, 61, 23, 19, 27⟩,
  ⟨5900653653, 61, 1, 27, 63⟩]

def mass (i j : Fin 6) (a b : Bool) : Nat :=
  (table.map fun r => if outcome r i j == (a,b) then r.weight else 0).sum

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem normalized : table.length = 79 ∧ (table.map Policy.weight).sum = denominator ∧
    0 < denominator ∧ ∀ i : Fin 6, lenSq (alice i) = 25 ∧ lenSq (bob i) = 25 := by
  decide +kernel

theorem same_law : ∀ i j : Fin 6, ∀ a b : Bool,
    500 * (mass i j a b : Int) = denominator * born i j a b := by
  decide +kernel

#print axioms N18.Six.normalized
#print axioms N18.Six.same_law
end N18.Six
