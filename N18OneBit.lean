import Std

/-!
Exact reduction for searching for a one-bit Bell inequality (Open Quantum Problems N18).
For a fixed Alice input x, row x a r is the integer payment summed over all Bob
inputs y when Alice outputs a and Bob uses the response table r. Multiplying by
a common denominator permits arbitrary rational Bell coefficients.
For a fixed pair of response tables, Alice may independently choose her output
and the one-bit message at each x. No assumption of no-signalling is imposed
on a deterministic protocol.
-/
namespace N18.BellSearch
variable {X Y : Type}
abbrev Row (X Y : Type) := X → Bool → (Y → Bool) → Int
abbrev Reply (Y : Type) := Bool → Y → Bool
abbrev Move := Bool × Bool  -- Alice output, message

def score (f : X → Int) : List X → Int
  | [] => 0
  | x :: tail => f x + score f tail

def pay (r : Row X Y) (b : Reply Y) (x : X) (u : Move) : Int := r x u.1 (b u.2)

def best (r : Row X Y) (b : Reply Y) (x : X) : Int :=
  max (max (r x false (b false)) (r x true (b false)))
      (max (r x false (b true)) (r x true (b true)))

theorem pay_le (r : Row X Y) (b : Reply Y) (x : X) (u : Move) :
    pay r b x u ≤ best r b x := by
  rcases u with ⟨a,m⟩
  cases a <;> cases m <;> simp only [pay,best] <;> omega

theorem attained (r : Row X Y) (b : Reply Y) (x : X) :
    ∃ u, pay r b x u = best r b x := by
  have four : ∀ p q s t : Int,
      let v := max (max p q) (max s t)
      p = v ∨ q = v ∨ s = v ∨ t = v := by
    intro p q s t
    dsimp only
    omega
  rcases four (r x false (b false)) (r x true (b false))
      (r x false (b true)) (r x true (b true)) with h|h|h|h
  · exact ⟨(false,false),h⟩
  · exact ⟨(true,false),h⟩
  · exact ⟨(false,true),h⟩
  · exact ⟨(true,true),h⟩

/-- The left side quantifies over every deterministic one-way strategy.
The right side needs just the two Bob response tables. -/
theorem bound_iff (xs : List X) (r : Row X Y) (L : Int) :
    (∀ (b : Reply Y) (u : X → Move), score (fun x => pay r b x (u x)) xs ≤ L) ↔
    (∀ b : Reply Y, score (best r b) xs ≤ L) := by
  constructor
  · intro h b
    let u : X → Move := fun x => Classical.choose (attained r b x)
    have e : (fun x => pay r b x (u x)) = best r b :=
      funext fun x => Classical.choose_spec (attained r b x)
    rw [← e]
    exact h b u
  · intro h b u
    apply Int.le_trans _ (h b)
    clear h
    induction xs with
    | nil => exact Int.le_refl _
    | cons x t ih => exact Int.add_le_add (pay_le r b x (u x)) ih

#print axioms N18.BellSearch.bound_iff
end N18.BellSearch
