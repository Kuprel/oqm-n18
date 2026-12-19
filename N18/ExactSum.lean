import N18.ExactMesh
import N18.ExactPair
import N18.AngularArea

namespace N18.Quadrature.Exact
open Finset
noncomputable section

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

def trap (F : XY → ℕ) (x : XY) : List XY → ℕ
  | [] => 0
  | y :: s => (y.1-x.1)*(F x + F y) + trap F y s

def layers (D : ℕ) (Y : ℕ → ℕ) (n a b c K S : ℕ) (t z : XY) : ℕ :=
  addUp (fun i => pair D a b c K S t.1 t.2 z.1 z.2 (Y i)) n

def value (D : ℕ) (Y : ℕ → ℕ) (n a b c K S : ℕ) (x : XY) (s : List XY) (t : XY) :=
  trap (layers D Y n a b c K S t) x s

variable {D a b : ℕ}

theorem addUp_cast (f : ℕ → ℕ) (n : ℕ) :
    (addUp f n : ℝ) = ∑ i ∈ range n, (f i:ℝ) := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,Nat.cast_add,ih,sum_range_succ]

theorem trap_eq (hD : 0 < D) (F : XY → ℕ) (G : ℝ → ℝ → ℝ)
    (h : ∀ z, (F z:ℝ) = (D:ℝ)^5 * G (read D z.1) (read D z.2))
    {x : XY} {s : List XY} (hx : chain (point D x) (s.map (point D))) :
    (trap F x s:ℝ) = 2 * (D:ℝ)^6 * area G (point D x) (s.map (point D)) := by
  induction s generalizing x with
  | nil => simp [trap,area]
  | cons y s ih =>
    have hd : (0:ℝ) < D := by exact_mod_cast hD
    have hz : x.1 ≤ y.1 := by
      have hc : (↑x.1:ℝ)/D < ↑y.1/D := hx.1.1
      exact_mod_cast ((div_lt_div_iff_of_pos_right hd).mp hc).le
    rw [trap,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hz,Nat.cast_add,h,h,ih hx.2,
        List.map_cons,area,← read_mul hD y.1,← read_mul hD x.1]
    simp only [point]
    ring

def certified (D : ℕ) (Y : ℕ → ℕ) (n : ℕ) (hn : 0 < n)
    (hY : ∀ i < n, node n i ≤ read D (Y i)) : Grid :=
  ⟨n,fun i => read D (Y i),hn,hY⟩

theorem value_eq (hD : 0 < D) (ha : a ≤ D) (hb : a ≤ b) (c K S : ℕ)
    {Y : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hY : ∀ i < n, node n i ≤ read D (Y i))
    {x : XY} {s : List XY} (hx : chain (point D x) (s.map (point D))) (t : XY) :
    (value D Y n a b c K S x s t : ℝ) = 2 * (D:ℝ)^6 *
     estimate (certified D Y n hn hY) (point D x) (s.map (point D))
        (read D a) (read D b) (read D c) (read D K) (read D S) (read D t.1) (read D t.2) := by
  apply trap_eq hD _ _ _ hx
  intro z
  rw [layers,addUp_cast,row,mul_sum]
  exact sum_congr rfl fun i _ => pair_eq hD ha hb c K S _ _ _ _ (Y i)

#print axioms value_eq
end
end N18.Quadrature.Exact
