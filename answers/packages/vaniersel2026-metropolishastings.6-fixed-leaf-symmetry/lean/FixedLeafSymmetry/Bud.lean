module

public import FixedLeafSymmetry.Delete

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

/-- A tree vertex with an ordering of its two children. -/
structure Bud (G : Net n) where
  t : G.V
  tree : G.K t = .tree
  child : Bool → G.V
  row (x) : G.w t x = point (child true) x + point (child false) x

namespace Bud

theorem exists_of_tree {t : G.V} (h : G.Simple) (ht : t ∈ G.trees) :
    ∃ a : Bud G, a.t = t := by
  have hk := (mem_filter.mp ht).2
  have he : #{y | 0 < G.w t y} = 2 := by
    have e : ∑ y, (if 0 < G.w t y then (1 : ℕ) else 0) = ∑ y, G.w t y := by
      exact sum_congr rfl fun y _ => by have := h t y; split <;> omega
    simpa [G.row, hk, Kind.out] using e
  obtain ⟨a,b,hne,hab⟩ := card_eq_two.mp he
  have ha : 0 < G.w t a := (mem_filter.mp (show a ∈ univ.filter (fun y => 0 < G.w t y)
    by rw [hab]; simp)).2
  have hb : 0 < G.w t b := (mem_filter.mp (show b ∈ univ.filter (fun y => 0 < G.w t y)
    by rw [hab]; simp)).2
  exact ⟨⟨t, hk, fun i => if i then a else b,
    (pair_shape (G.row_le t) ha hb hne).2⟩, rfl⟩

abbrev Space (G : Net n) := G.V ⊕ (Bool × Bool)

def base (x : G.V) : Space G := .inl x

def twig (i : Bool) : Space G := .inr (true,i)

def joint (i : Bool) : Space G := .inr (false,i)

def kind (G : Net n) : Space G → Kind n
  | .inl x => G.K x
  | .inr (true,_) => .tree
  | .inr (false,_) => .ret

variable (a : Bud G)

def wire : Space G → Space G → ℕ
  | .inl x, .inl y => if a.t = x then 0 else G.w x y
  | .inl x, .inr (true,_) => point a.t x
  | .inr (true,_), .inr (false,_) => 1
  | .inr (false,i), .inl y => point (a.child i) y
  | _, _ => 0

theorem rows (x : Space G) : ∑ y, a.wire x y = (kind G x).out := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases x with x|⟨(_|_),i⟩
  · by_cases hx : a.t = x
    · subst x; simp [wire, kind, a.tree, Kind.out]
    simp [wire, kind, hx, point_ne hx, G.row]
  · simp [wire, kind, Kind.out]
  simp [wire, kind, Kind.out]

theorem columns (y : Space G) : ∑ x, a.wire x y = (kind G y).inn := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases y with y|⟨(_|_),i⟩
  · have he : ∑ x, ((if a.t = x then 0 else G.w x y) + (if a.t = x then G.w x y else 0)) =
        (G.K y).inn := by
      rw [← G.col]; exact sum_congr rfl fun x _ => by split <;> simp
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, a.row] at he
    simpa [wire, kind, Fintype.sum_bool] using he
  · simp [wire, kind, Kind.inn]
  simp [wire, kind, Kind.inn]

def level : Space G → ℕ
  | .inl x => 3 * G.height x
  | .inr (true,_) => 3 * G.height a.t + 1
  | .inr (false,_) => 3 * G.height a.t + 2

theorem climbs (x y : Space G) (h : 0 < a.wire x y) : a.level x < a.level y := by
  rcases x with x|⟨(_|_),i⟩ <;> rcases y with y|⟨(_|_),j⟩ <;> simp [wire, level] at h ⊢
  · split at h
    · contradiction
    exact G.climbs h
  · have he : a.t = x := by_contra fun hn => by simp [point_ne hn] at h
    rw [he]
  · have e : 0 < G.w a.t y := by rw [a.row]; cases i <;> omega
    have := G.climbs e
    omega

theorem outside (G : Net n) {k : Kind n} (h : ∃! x, G.K x = k)
    (ht : .tree ≠ k) (hr : .ret ≠ k) : ∃! x, kind G x = k := by
  obtain ⟨x, hx, hu⟩ := h
  refine ⟨base x, hx, ?_⟩
  rintro (y|⟨(_|_),i⟩) hy
  · exact congrArg base (hu _ hy)
  · exact (hr hy).elim
  exact (ht hy).elim

/-- Expand a tree vertex into the crossed cherry with two distinct exits. -/
def expand : Net n where
  V := Space G
  K := kind G
  w := a.wire
  row := a.rows
  col := a.columns
  stem := outside G G.stem (by simp) (by simp)
  leaves i := outside G (G.leaves i) (by simp) (by simp)
  acyclic := ⟨a.level, a.climbs⟩

theorem rank : a.expand.rank = G.rank + 2 := by
  have h : Fintype.card a.expand.V = Fintype.card G.V + 4 := by
    change Fintype.card (G.V ⊕ (Bool × Bool)) = _
    simp
  rw [G.sizes.1, a.expand.sizes.1] at h
  omega

theorem simple (h : G.Simple) : a.expand.Simple := by
  change ∀ x y : Space G, a.wire x y ≤ 1
  rintro (x|⟨(_|_),i⟩) (y|⟨(_|_),j⟩) <;> simp [wire, point]
  all_goals split <;> first | exact h _ _ | omega

def flip (G : Net n) : Space G → Space G
  | .inr (true,i) => .inr (true,!i)
  | x => x

def swap : a.expand.Iso a.expand where
  f := ⟨flip G, flip G,
    by rintro (x|⟨(_|_),i⟩) <;> simp [flip] <;> rfl, by rintro (x|⟨(_|_),i⟩) <;> simp [flip] <;> rfl⟩
  kind := by
    change ∀ x : Space G, kind G (flip G x) = kind G x
    rintro (x|⟨(_|_),i⟩) <;> rfl
  arc := by
    change ∀ x y : Space G, a.wire (flip G x) (flip G y) = a.wire x y
    rintro (x|⟨(_|_),i⟩) (y|⟨(_|_),j⟩) <;> rfl

theorem symm : a.expand.Symmetric :=
  ⟨a.swap, twig true, by change twig (G := G) false ≠ twig true; simp [twig]⟩

end Bud

end Net

end
end FixedLeafSymmetry
