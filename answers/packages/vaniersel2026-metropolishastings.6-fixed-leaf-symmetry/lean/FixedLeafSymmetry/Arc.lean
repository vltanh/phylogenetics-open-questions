module

public import FixedLeafSymmetry.Swap

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

def edges (G : Net n) : Finset (G.V × G.V) := univ.filter fun p => 0 < G.w p.1 p.2

def doubles (G : Net n) : Finset (G.V × G.V) := univ.filter fun p => G.w p.1 p.2 = 2

def incoming (G : Net n) : Finset (G.V × G.V) := G.edges.filter fun p => G.K p.2 = .ret

def insertions (G : Net n) := G.edges.offDiag.filter fun p =>
  G.height p.1.1 ≤ G.height p.2.1

@[simp] theorem mem_edges (p : G.V × G.V) : p ∈ G.edges ↔ 0 < G.w p.1 p.2 := by simp [edges]

@[simp] theorem mem_doubles (p : G.V × G.V) :
    p ∈ G.doubles ↔ G.w p.1 p.2 = 2 := by simp [doubles]

@[simp] theorem mem_incoming (p : G.V × G.V) :
    p ∈ G.incoming ↔ 0 < G.w p.1 p.2 ∧ G.K p.2 = .ret := by simp [incoming]

@[simp] theorem mem_insertions (p) : p ∈ G.insertions ↔ 0 < G.w p.1.1 p.1.2 ∧
    0 < G.w p.2.1 p.2.2 ∧ p.1 ≠ p.2 ∧ G.height p.1.1 ≤ G.height p.2.1 := by
  simp [insertions, and_assoc]

theorem doubles_pos (h : ¬G.Simple) : 0 < G.doubles.card := by
  unfold Simple at h
  push Not at h
  obtain ⟨x, y, h⟩ := h
  exact card_pos.mpr ⟨(x,y), (mem_doubles _).mpr (le_antisymm (G.w_le x y) h)⟩

theorem edge_count (G : Net n) :
    G.edges.card ≤ arcCount n G.rank ∧ (G.Simple → G.edges.card = arcCount n G.rank) := by
  rw [← G.sizes.2]
  have h : G.edges.card = ∑ x, ∑ y, (if 0 < G.w x y then 1 else 0) := by
    have q := Fintype.sum_prod_type (fun p : G.V × G.V => if 0 < G.w p.1 p.2 then 1 else (0 : ℕ))
    simpa only [edges, sum_boole, Nat.cast_id] using q
  rw [h, arcs]
  constructor
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ => by split <;> omega
  intro hg
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    have := hg x y
    split <;> omega

theorem incoming_count (G : Net n) : G.incoming.card ≤ 2 * G.rank := by
  have h := Fintype.sum_prod_type (fun p : G.V × G.V =>
    if 0 < G.w p.1 p.2 ∧ G.K p.2 = .ret then 1 else (0 : ℕ))
  have he : G.incoming.card = ∑ x, ∑ y, (if 0 < G.w x y ∧ G.K y = .ret then 1 else 0) := by
    simpa only [incoming, edges, filter_filter, sum_boole, Nat.cast_id] using h
  rw [he, sum_comm]
  calc
    _ ≤ ∑ y, (2 * if G.K y = .ret then 1 else 0) := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G.K y = .ret
      · simp only [hy, and_true, ↓reduceIte, mul_one]
        exact (sum_le_sum (g := fun x => G.w x y) fun _ _ => by split <;> omega).trans (G.col_le y)
      simp [hy]
    _ = _ := by rw [← mul_sum, sum_boole, Nat.cast_id, rank]

theorem insertion_count (h : G.Simple) : arcCount n G.rank * arcCount n G.rank ≤
    arcCount n G.rank + 2 * G.insertions.card := by
  have inc : G.edges.offDiag ⊆ G.insertions ∪ G.insertions.image Prod.swap := by
    rintro ⟨e, d⟩ hp
    obtain ⟨he, hd, hn⟩ := mem_offDiag.mp hp
    rcases le_total (G.height e.1) (G.height d.1) with hl|hl
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hp, hl⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(d,e),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨hd, he, Ne.symm hn⟩, hl⟩, rfl⟩))
  have hh := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [offDiag_card, (G.edge_count.2 h)] at hh
  omega

abbrev Extra (X : Type) := X ⊕ Bool

def old {X : Type} (x : X) : Extra X := .inl x

def fork {X : Type} : Extra X := .inr true

def merge {X : Type} : Extra X := .inr false

theorem sum_extra {X : Type} [Fintype X] (f : Extra X → ℕ) :
    ∑ x, f x = ∑ x, f (old x) + (f fork + f merge) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

theorem unique_weight {X : Type} [Fintype X] {w : X → ℕ} (h : ∑ x, w x = 1) :
    ∃ x, ∀ y, w y = point x y := by
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, w x ≠ 0 by omega)
  have hle (i) (_ : i ∈ (univ : Finset X)) : point x i ≤ w i := by
    unfold point
    split
    · subst i
      omega
    omega
  exact ⟨x, fun y => ((sum_eq_sum_iff_of_le hle).mp
    (by rw [sum_point, h]) y (mem_univ _)).symm⟩

end Net

end
end FixedLeafSymmetry
