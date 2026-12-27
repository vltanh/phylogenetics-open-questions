module

public import HybridBudget.Main
public import HybridBudget.CombDefs

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation


namespace Boards

abbrev Node (n : ℕ) := Fin (n+1)
structure Board (d n : ℕ) where
  parent : Node n → Node n × Node n
  tip : Fin d → Fin 3 → Node n

variable {d n : ℕ} (b : Board d n) {v w : Node n} {X : Finset ℕ}
    {T : Table} {A : Fin d → Group} {t : Triplet}

def edge (x y : Node n) :=
  y ≠ 0 ∧ (x = (b.parent y).1 ∨ x = (b.parent y).2)

instance (x y : Node n) : Decidable (edge b x y) := by unfold edge; infer_instance

def forks (v : Node n) := (univ.filter (edge b v)).card

def split (v : Node n) := (b.parent v).1 ≠ (b.parent v).2

instance (v : Node n) : Decidable (split b v) := by unfold split; infer_instance

def Safe :=
  (∀ v, v ≠ 0 → (b.parent v).1 < v ∧ (b.parent v).2 < v) ∧
  (∀ v, forks b v ≤ 2 ∧ (split b v → forks b v ≤ 1)) ∧
  (univ.filter (split b)).card ≤ d + 1 ∧
  (∀ i p, forks b (b.tip i p) = 0 ∧ ¬split b (b.tip i p)) ∧
  ∀ i p j q, b.tip i p = b.tip j q → i = j ∧ p = q

instance : Decidable (Safe b) := by unfold Safe; infer_instance

variable {b}

lemma Safe.lt (h : Safe b) (e : edge b v w) : v < w := by
  rcases e with ⟨z,rfl|rfl⟩
  · exact (h.1 _ z).1
  exact (h.1 _ z).2

lemma lower (j : Join (edge b) v) : split b v := by
  intro e
  apply j
  rintro u w ⟨_,a⟩ ⟨_,c⟩
  rw [e] at a c
  exact (a.elim id id).trans (c.elim id id).symm

lemma Safe.budget (h : Safe b) : mass (edge b) ≤ d+1 :=
  (card_le_card (show joins (edge b) ⊆ univ.filter (split b) from
    fun _ v => mem_filter.mpr ⟨mem_univ _,lower (mem_joins.mp v)⟩)).trans h.2.2.1

lemma Safe.paths (h : Safe b) (v : Node n) : Path (edge b) 0 v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases z : v = 0
    · rw [z]
    exact .tail (ih _ (h.1 v z).1) ⟨z,.inl rfl⟩

lemma forks_eq (b : Board d n) (v) : (region (edge b v)).card = forks b v := by
  have e : region (edge b v) = univ.filter (edge b v) := by ext; simp
  rw [e,forks]

lemma Safe.frame (h : Safe b) : Frame (edge b) 0 := by
  refine ⟨?_,fun _ _ _ => h.paths _,?_,fun v => two_of_card
    ((forks_eq b v).trans_le (h.2.1 v).1),fun v j => one_iff.mpr
    ((forks_eq b v).trans_le ((h.2.1 v).2 (lower j)))⟩
  · intro v z
    have le {x y} (e : TransGen (edge b) x y) : x < y := by
      induction e with
      | single f => exact h.lt f
      | tail _ f k => exact lt_trans k (h.lt f)
    exact (le z).false
  intro v u w z a c e neq
  rcases a.2 with rfl|rfl <;> rcases c.2 with rfl|rfl <;> simp_all only [ne_eq,not_true_eq_false]
  · exact e.2
  exact e.2.symm

variable (b)

/-- A mask describes the vertices below a chosen root in a switching. -/
def mark (c : ℕ) (v : Node n) := c.testBit v.val = true

instance (c : ℕ) (v : Node n) : Decidable (mark c v) := by unfold mark; infer_instance

def check (r : Node n) (c : ℕ) :=
  mark c r ∧ ¬mark c (0 : Node n) ∧
    ∀ v, v ≠ r → v ≠ 0 →
      ((mark c (b.parent v).1 ↔ mark c v) ∨ (mark c (b.parent v).2 ↔ mark c v))

instance (r : Node n) (c : ℕ) : Decidable (check b r c) := by unfold check; infer_instance

lemma paints {r : Node n} {c} (h : check b r c) : Marker (edge b) r (mark c) := by
  refine ⟨h.1,?_⟩
  intro v e g
  have z : v ≠ 0 := by
    rintro rfl
    exact (g.elim h.2.1 (by rintro ⟨_,f⟩; exact f.1 rfl))
  rcases h.2.2 _ e z with a|a
  · exact ⟨_,⟨z,.inl rfl⟩,a⟩
  exact ⟨_,⟨z,.inr rfl⟩,a⟩

abbrev Paint (n : ℕ) := Node n × ℕ

def Design (pairs : Fin d → Fin 3 → Paint n) (groups : Fin d → Fin d → Paint n)
    (outer inner : Paint n) :=
  (∀ i s, check b (pairs i s).1 (pairs i s).2 ∧
    ∀ p, mark (pairs i s).2 (b.tip i p) ↔ p ≠ s) ∧
  (∀ i j, i ≠ j → check b (groups i j).1 (groups i j).2 ∧
    ∀ p, mark (groups i j).2 (b.tip i p) ∧ ¬mark (groups i j).2 (b.tip j p)) ∧
  (check b outer.1 outer.2 ∧ ∀ j p, mark outer.2 (b.tip j p) ↔ j.val ≠ 1) ∧
  (check b inner.1 inner.2 ∧ ∀ j p, (j.val = 0 → ¬mark inner.2 (b.tip j p)) ∧
    (j.val ≠ 0 → j.val ≠ 1 → mark inner.2 (b.tip j p)))

set_option synthInstance.maxSize 4096 in
instance (pairs : Fin d → Fin 3 → Paint n) (groups : Fin d → Fin d → Paint n)
    (outer inner : Paint n) : Decidable (Design b pairs groups outer inner) := by
  unfold Design; infer_instance

end Boards

end HybridBudget
