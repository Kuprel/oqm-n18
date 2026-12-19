import N18.CertificateData

/-!
# A binary search for angular sums of positive parts

For a decreasing sequence of nodes, the terms above a given threshold
form a prefix. Store its possible sums and lengths at the leaves. The
check verifies the ordering and the accumulated data at every leaf.
-/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate Finset

inductive Tree
  | leaf (s k : ℕ)
  | split (y : ℕ) (before after : Tree)

namespace Tree

def nodes : Tree → List ℕ
  | .leaf _ _ => []
  | .split y a b => a.nodes ++ y :: b.nodes

def ok : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf x n, s, k, _, _ => x == s && n == k
  | .split y a b, s, k, l, h =>
      decide (l ≤ y ∧ y ≤ h) && a.ok s k y h &&
      b.ok (s+a.nodes.sum+y) (k+a.nodes.length+1) l y

def query (B V : ℕ) : Tree → ℕ
  | .leaf s k => B*s - V*k
  | .split y a b => if V < B*y then b.query B V else a.query B V

variable {s k l h : ℕ} {t : Tree}

theorem ordered (ht : t.ok s k l h = true) {y : ℕ} (hy : y ∈ t.nodes) :
    l ≤ y ∧ y ≤ h := by
  induction t generalizing s k l h with
  | leaf => simp [nodes] at hy
  | split x a b ha hb =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
    simp only [nodes,List.mem_append,List.mem_cons] at hy
    rcases hy with hy|rfl|hy
    · exact ⟨ht.1.1.1.trans (ha ht.1.2 hy).1,(ha ht.1.2 hy).2⟩
    · exact ht.1.1
    · exact ⟨(hb ht.2 hy).1,(hb ht.2 hy).2.trans ht.1.1.2⟩

def pay (B V : ℕ) (xs : List ℕ) := (xs.map fun y => B*y - V).sum

theorem above {xs : List ℕ} {B V : ℕ} (he : ∀ y ∈ xs, V ≤ B*y) :
    pay B V xs + V*xs.length = B*xs.sum := by
  induction xs with
  | nil => simp [pay]
  | cons y ys ih =>
    have h := he y List.mem_cons_self
    have h' := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    simp only [pay,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add] at *
    omega

theorem inactive {xs : List ℕ} {B V : ℕ} (he : ∀ y ∈ xs, B*y ≤ V) :
    pay B V xs = 0 := by
  induction xs with
  | nil => simp [pay]
  | cons y ys ih =>
    have h := he y List.mem_cons_self
    have h' := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    simp only [pay,List.map_cons,List.sum_cons,Nat.sub_eq_zero_of_le h] at *
    exact Nat.zero_add _ |>.trans h'

theorem query_eq {B V : ℕ} (ht : t.ok s k l h = true) (hs : V*k ≤ B*s) :
    t.query B V = (B*s - V*k) + pay B V t.nodes := by
  induction t generalizing s k l h with
  | leaf x n =>
    simp only [ok,Bool.and_eq_true,beq_iff_eq] at ht
    simp [nodes,query,ht.1,ht.2,pay]
  | split x a b ha hb =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
    have e : pay B V (Tree.split x a b).nodes =
        pay B V a.nodes + ((B*x - V) + pay B V b.nodes) := by
      simp [pay,nodes]
    rw [e,query]
    split
    next hx =>
      have u : pay B V a.nodes + V*a.nodes.length = B*a.nodes.sum :=
        above fun z hz => hx.le.trans (Nat.mul_le_mul_left _ (ordered ht.1.2 hz).1)
      have hs' : V*(k+a.nodes.length+1) ≤ B*(s+a.nodes.sum+x) := by
        simp only [Nat.mul_add,Nat.mul_one]
        omega
      rw [hb ht.2 hs']
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    next hx =>
      have h' : B*x ≤ V := Nat.le_of_not_gt hx
      have u : pay B V b.nodes = 0 :=
        inactive fun z hz => (Nat.mul_le_mul_left _ (ordered ht.2 hz).2).trans h'
      rw [ha ht.1.2 hs,u,Nat.sub_eq_zero_of_le h',Nat.add_zero]

end Tree

structure Rule where
  angles : Angles
  tree : Tree
  ordered : tree.ok 0 0 0 D = true
  repr : tree.nodes = (List.range angles.n).map angles.y

theorem Rule.query_eq (r : Rule) (B V : ℕ) :
    r.tree.query B V = ∑ i ∈ range r.angles.n, (B*r.angles.y i - V) := by
  rw [Tree.query_eq r.ordered (by simp),r.repr,Tree.pay,List.map_map]
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.zero_add,Function.comp_def]
  generalize r.angles.n = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

#print axioms Rule.query_eq
end N18.Coupled

