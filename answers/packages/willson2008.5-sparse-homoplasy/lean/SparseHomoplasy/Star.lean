module

public import SparseHomoplasy.Trees

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Star

variable {d g l : ℕ}

def tip (d : ℕ) : Fin (d + 2) := Fin.last (d + 1)

def taxa (d : ℕ) : Fin (d + 1) ↪ Fin (d + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩

def leaves (d : ℕ) := (univ.image (taxa d)).erase 0

def star (d : ℕ) : Network (d + 1) (d + 2) where
  name := taxa d
  rootName := 0
  arcs := insert (0, tip d) ((leaves d).image fun x => (tip d, x))

variable {a b v : Fin (d + 2)}

lemma tip_ne (d : ℕ) : tip d ≠ 0 := by simp [tip, Fin.ext_iff]

lemma hidden : a ∈ (star d).samples ↔ a ≠ tip d := by
  rw [mem_samples]
  constructor
  · rintro ⟨i, rfl⟩
    change Fin.castSucc i ≠ Fin.last _
    exact Fin.castSucc_ne_last _
  intro h
  have n : a.val < d + 1 := by
    have : a.val ≠ d + 1 := fun eq => h (Fin.ext eq)
    omega
  exact ⟨⟨a.val, n⟩, Fin.ext rfl⟩

lemma leaf : a ∈ leaves d ↔ a ≠ 0 ∧ a ≠ tip d :=
  mem_erase.trans (and_congr_right fun _ => hidden)

lemma edge : (a, b) ∈ (star d).arcs ↔
    a = 0 ∧ b = tip d ∨ a = tip d ∧ b ∈ leaves d := by
  simp [star, and_comm, eq_comm]

lemma par (bv : b ≠ 0) : (parents (star d) b).card = 1 := by
  apply card_eq_one.mpr
  by_cases h : b = tip d
  · refine ⟨0, ?_⟩
    ext x
    simp [edge, leaf, h]
  refine ⟨tip d, ?_⟩
  ext x
  simp [edge, leaf, h, bv]

lemma root_card (d : ℕ) : (parents (star d) 0).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x
  simp [edge, leaf, (tip_ne d).symm]

lemma no_hybrid (v : Fin (d + 2)) : ¬ 2 ≤ (parents (star d) v).card := by
  by_cases h : v = 0
  · rw [h, root_card]
    omega
  rw [par h]
  omega

def level (d : ℕ) (x : Fin (d + 2)) : ℕ := if x = 0 then 0 else if x = tip d then 1 else 2

lemma clock (d : ℕ) : Clock (star d) (level d) := by
  constructor
  · intro x
    change (parents (star d) x).card = 0 ↔ x = 0
    by_cases h : x = 0
    · simp [h, root_card]
    simp [par h, h]
  · intro x y a
    rcases edge.mp a with ⟨rfl, rfl⟩|⟨rfl, hy⟩
    · simp [level, tip_ne]
    obtain ⟨ne, ne'⟩ := leaf.mp hy
    simp [level, ne, ne', tip_ne]
  · exact fun _ x _ h => (no_hybrid x h).elim

lemma children (d : ℕ) : normalChildren (star d) (tip d) = leaves d := by
  ext x
  rw [mem_children, edge]
  simp only [tip_ne, false_and, true_and, false_or]
  exact and_iff_left_of_imp fun h => par (leaf.mp h).1

lemma degree (d : ℕ) : (normalChildren (star d) (tip d)).card = d := by
  have h : (0 : Fin (d + 2)) ∈ univ.image (taxa d) :=
    mem_image.mpr ⟨0, mem_univ _, rfl⟩
  rw [children, leaves, card_erase_of_mem h, card_image_of_injective _ (taxa d).injective]
  simp

lemma split (h : 2 ≤ d) : Branching (star d) := by
  intro v hv
  have eq : v = tip d := not_not.mp (mt hidden.mpr hv)
  rw [eq, degree]
  exact ⟨h, fun _ y _ _ hy => (no_hybrid y hy).elim⟩

def lowOrigin (g l : ℕ) : Fin (g + l + 1 + 2) := ⟨1, by omega⟩

def variant (g l : ℕ) (z : Bool) : History (g + l + 1 + 2) 1 where
  origin _ := some (if z then tip (g + l + 1) else lowOrigin g l)
  bit _ x := if x = tip (g + l + 1) then z else decide (0 < x.val ∧ x.val ≤ g + 1)

lemma bit_root (z : Bool) :
    (variant g l z).bit 0 (star (g + l + 1)).root = false := by
  change (variant g l z).bit 0 0 = false
  simp [variant, (tip_ne _).symm]

lemma bit_tip (z : Bool) : (variant g l z).bit 0 (tip (g + l + 1)) = z := by
  simp [variant]

lemma bit_leaf (z : Bool) {x : Fin (g + l + 1 + 2)} (hx : x ∈ leaves (g + l + 1)) :
    (variant g l z).bit 0 x = true ↔ x.val ≤ g + 1 := by
  obtain ⟨ne, nv⟩ := leaf.mp hx
  have : 0 < x := Fin.pos_of_ne_zero ne
  simp [variant, this, nv]

lemma agree (g l : ℕ) :
    Observation (star (g + l + 1)) (variant g l false) 0 =
      Observation (star (g + l + 1)) (variant g l true) 0 := by
  funext i
  have h := hidden.mp (mem_samples.mpr ⟨i, rfl⟩ : (star (g + l + 1)).name i ∈ (star (g + l + 1)).samples)
  simp [Observation, variant, h]

lemma origin_ok (z : Bool) (v : Fin (g + l + 1 + 2))
    (o : (variant g l z).origin 0 = some v) :
    (variant g l z).bit 0 v = true ∧
      ((parents (star (g + l + 1)) v).card = 1 →
        ∀ p ∈ parents (star (g + l + 1)) v, (variant g l z).bit 0 p = false) := by
  cases z
  · have eq : lowOrigin g l = v := Option.some.inj o
    subst v
    have ne : lowOrigin g l ≠ tip (g + l + 1) := by
      simp [lowOrigin, tip, Fin.ext_iff]
    constructor
    · simp [variant, lowOrigin, tip, Fin.ext_iff]
    intro _ p hp
    rcases edge.mp (mem_parents.mp hp) with ⟨_, e⟩|⟨rfl, _⟩
    · exact (ne e).elim
    exact bit_tip _
  have eq : tip (g + l + 1) = v := Option.some.inj o
  subst v
  refine ⟨bit_tip _, ?_⟩
  intro _ p hp
  rcases edge.mp (mem_parents.mp hp) with ⟨rfl, _⟩|⟨_, h⟩
  · exact bit_root _
  exact ((leaf.mp h).2 rfl).elim

lemma extra_gains (g l : ℕ) (z : Bool) :
    ((AuditGains (star (g + l + 1)) (variant g l z) 0).filter
      fun a => (variant g l z).origin 0 ≠ some a.2).card ≤ g := by
  let f (i : Fin g) := (tip (g + l + 1), (⟨i.val + 2, by omega⟩ : Fin (g + l + 1 + 2)))
  have h : (univ.image f).card ≤ g := by simpa using card_image_le (s := univ) (f := f)
  refine le_trans (card_le_card ?_) h
  rintro ⟨x, y⟩ hm
  obtain ⟨ha, ne⟩ := mem_filter.mp hm
  obtain ⟨a, _, bx, by'⟩ := mem_filter.mp ha
  change (variant g l z).origin 0 ≠ some y at ne
  change (x, y) ∈ (star (g + l + 1)).arcs at a
  change (variant g l z).bit 0 x = false at bx
  change (variant g l z).bit 0 y = true at by'
  rcases edge.mp a with ⟨rfl, rfl⟩|⟨rfl, hy⟩
  · rw [bit_tip] at by'
    subst z
    exact (ne rfl).elim
  rw [bit_tip] at bx
  subst z
  have le := (bit_leaf _ hy).mp by'
  have n0 : y.val ≠ 0 := fun eq => (leaf.mp hy).1 (Fin.ext eq)
  have n1 : y.val ≠ 1 := fun eq => ne (congrArg some (Fin.ext eq.symm : lowOrigin g l = y))
  refine mem_image.mpr ⟨⟨y.val - 2, by omega⟩, mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
  change y.val - 2 + 2 = y.val
  omega

lemma losses (g l : ℕ) (z : Bool) :
    (AuditLosses (star (g + l + 1)) (variant g l z) 0).card ≤ l := by
  let f (i : Fin l) :=
    (tip (g + l + 1), (⟨i.val + g + 2, by omega⟩ : Fin (g + l + 1 + 2)))
  have h : (univ.image f).card ≤ l := by simpa using card_image_le (s := univ) (f := f)
  refine le_trans (card_le_card ?_) h
  rintro ⟨x, y⟩ hm
  obtain ⟨a, _, bx, by'⟩ := mem_filter.mp hm
  change (x, y) ∈ (star (g + l + 1)).arcs at a
  change (variant g l z).bit 0 x = true at bx
  change (variant g l z).bit 0 y = false at by'
  rcases edge.mp a with ⟨rfl, _⟩|⟨rfl, hy⟩
  · exact (Bool.false_ne_true ((bit_root z (g := g) (l := l)).symm.trans bx)).elim
  have high : ¬ y.val ≤ g + 1 := fun h =>
    Bool.false_ne_true (by'.symm.trans ((bit_leaf z hy).mpr h))
  have low := (leaf.mp hy).2
  have bound : y.val ≠ g + l + 1 + 1 := fun eq => low (Fin.ext eq)
  refine mem_image.mpr ⟨⟨y.val - g - 2, by omega⟩, mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
  change y.val - g - 2 + g + 2 = y.val
  omega

lemma sparse (g l : ℕ) (z : Bool) :
    SparseAt (star (g + l + 1)) (variant g l z) 0 g l :=
  ⟨bit_root z, origin_ok z, extra_gains _ _ _, losses _ _ _, fun v h => (no_hybrid v h).elim⟩

end Star

end SparseHomoplasy
