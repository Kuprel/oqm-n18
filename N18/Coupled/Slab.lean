import N18.Coupled.Rows

/-! # Reading a table of exact checks on a bias interval -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate Finset
noncomputable section

def side (c S b : ℕ) (g : Count) := Edge.mk (read D c) (read D S) (read D b) g.unit

theorem Rule.test_sound (r : Rule) (z t : Polygon) (c S a : ℕ)
    (v : Count) (b : ℕ) (g : Count) (m : ℕ)
    (hb : (Count.bill c a v b g).Bounded)
    (ht : r.test z t c S a v b g m = true) :
    (side c S b g).Check r.grid (point D z.x) (z.xs.map (point D)) (read D a) v.unit (read D m) := by
  refine check_of_vertices z.spans t.spans hb (read_nneg _ _) ?_
  intro x hx
  rw [← List.map_cons] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact r.entry_sound c S a v b g m z.spans.2 (List.all_eq_true.mp ht y hy)

structure Slab where
  c₀ : ℕ
  c₁ : ℕ
  S₀ : ℕ
  S₁ : ℕ
  fits : ∃ d y : ℝ, 0 < y ∧ d^2+y^2 ≤ 1 ∧
    (side c₀ S₀ 0 ⟨0,0⟩).Fits d y ∧ (side c₁ S₁ 0 ⟨0,0⟩).Fits d y

structure Slab.At (q : Slab) (p l r : ℝ) : Prop where
  hp : 1/2 < p
  hq : p < 1
  hl : 0 ≤ l
  hr : 0 ≤ r
  sum : l+r=1
  eq : bias p = l*read D q.c₀+r*read D q.c₁

theorem Slab.represent (q : Slab) {p : ℝ} (hp : 1/2 < p) (hq : p < 1)
    (hc : read D q.c₀ ≤ bias p) (hd : bias p ≤ read D q.c₁) :
    ∃ l r, q.At p l r := by
  rcases (hc.trans hd).eq_or_lt with he|he
  · exact ⟨1,0,hp,hq,zero_le_one,le_rfl,by ring,by simpa using le_antisymm (hd.trans he.ge) hc⟩
  let r := (bias p-read D q.c₀)/(read D q.c₁-read D q.c₀)
  have h := sub_pos.mpr he
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hc) h.le
  have hl : r ≤ 1 := (div_le_one h).mpr (sub_le_sub_right hd _)
  refine ⟨1-r,r,hp,hq,sub_nonneg.mpr hl,hr,by ring,?_⟩
  unfold r
  field_simp
  ring

structure Line where
  a : ℕ
  b₀ : ℕ
  g₀ : Count
  b₁ : ℕ
  g₁ : Count
  m : ℕ

def Line.get (x : Line) (l r : ℝ) : Knot :=
  ⟨read D x.a,l*read D x.b₀+r*read D x.b₁,l*x.g₀.unit+r*x.g₁.unit,read D x.m⟩

def Line.Bounded (x : Line) : Prop :=
  |read D x.a| ≤ 1 ∧ |read D x.b₀| ≤ 1 ∧ |x.g₀.unit| ≤ 1 ∧
   |read D x.b₁| ≤ 1 ∧ |x.g₁.unit| ≤ 1

def Line.Ends (x : Line) (u v : Count) : Prop :=
  x.Bounded ∧ u.unit = lo (read D x.a) ∧ v.unit = hi (read D x.a) ∧
  |u.unit| ≤ 1 ∧ |v.unit| ≤ 1

variable {q : Slab} {p l r : ℝ}

theorem one_edge (hq : q.At p l r) (j : Rule) (z t : Polygon) (x : Line) (v : Count)
    (hx : x.Bounded) (hv : |v.unit| ≤ 1)
    (h₀ : j.test z t q.c₀ q.S₀ x.a v x.b₀ x.g₀ x.m = true)
    (h₁ : j.test z t q.c₁ q.S₁ x.a v x.b₁ x.g₁ x.m = true) :
    Pass p (read D x.a) v.unit (x.get l r).b (x.get l r).g (read D x.m) := by
  let e := side q.c₀ q.S₀ x.b₀ x.g₀
  let f := side q.c₁ q.S₁ x.b₁ x.g₁
  have he : (Count.bill q.c₀ x.a v x.b₀ x.g₀).Bounded :=
    ⟨hx.1,hv,hx.2.1,hx.2.2.1⟩
  have hf : (Count.bill q.c₁ x.a v x.b₁ x.g₁).Bounded :=
    ⟨hx.1,hv,hx.2.2.2.1,hx.2.2.2.2⟩
  obtain ⟨d,y,hy,hd,hs,hs'⟩ := q.fits
  have hS := tangent (e:=e) (f:=f) hq.hp hq.hq hy hd hq.hl hq.hr hq.sum hq.eq hs hs'
  exact grid_valid (e:=e) (f:=f) z.spans hq.hl hq.hr hq.sum hq.eq he hf hS
    (j.test_sound z t _ _ _ _ _ _ _ he h₀)
    (j.test_sound z t _ _ _ _ _ _ _ hf h₁)

theorem check_line (hq : q.At p l r) (j : Rule) (z t : Polygon) (x : Line) (u v : Count)
    (hx : x.Ends u v)
    (test :
      j.test z t q.c₀ q.S₀ x.a u x.b₀ x.g₀ x.m = true ∧
      j.test z t q.c₀ q.S₀ x.a v x.b₀ x.g₀ x.m = true ∧
      j.test z t q.c₁ q.S₁ x.a u x.b₁ x.g₁ x.m = true ∧
      j.test z t q.c₁ q.S₁ x.a v x.b₁ x.g₁ x.m = true) :
    (x.get l r).Valid p := by
  unfold Knot.Valid
  change Pass p (read D x.a) (lo (read D x.a)) _ _ (read D x.m) ∧
    Pass p (read D x.a) (hi (read D x.a)) _ _ (read D x.m)
  rw [← hx.2.1,← hx.2.2.1]
  exact ⟨one_edge hq j z t x u hx.1 hx.2.2.2.1 test.1 test.2.2.1,
    one_edge hq j z t x v hx.1 hx.2.2.2.2 test.2.1 test.2.2.2⟩

#print axioms check_line
end
end N18.Coupled
