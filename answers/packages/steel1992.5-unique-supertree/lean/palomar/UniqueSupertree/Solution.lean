module
public import Mathlib
public noncomputable section

namespace UniqueSupertree

abbrev Labels := Finset ℕ
abbrev Hierarchy := Finset Labels

/-- All clades of a rooted leaf-labelled tree, including the root and leaves. -/
def Tree (U : Labels) (H : Hierarchy) : Prop :=
  U.Nonempty ∧ U ∈ H ∧ (∀ x ∈ U, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ U) ∧
  ∀ A ∈ H, ∀ B ∈ H, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Quartet.taxa (q : Quartet) : Labels := {q.a,q.b,q.c,q.d}

/-- Canonical order of the two pairs and of the entries in each pair. -/
def Quartet.valid (q : Quartet) (X : Labels) : Prop :=
  q.taxa ⊆ X ∧ q.taxa.card = 4 ∧ q.a < q.b ∧ q.c < q.d ∧ q.a < q.c

def Quartet.side (q : Quartet) (s : Bool) : Labels :=
  if s then {q.a, q.b} else {q.c, q.d}

def separates (C : Labels) (q : Quartet) : Prop :=
  (q.a ∈ C ∧ q.b ∈ C ∧ q.c ∉ C ∧ q.d ∉ C) ∨
  (q.c ∈ C ∧ q.d ∈ C ∧ q.a ∉ C ∧ q.b ∉ C)

def displays (H : Hierarchy) (q : Quartet) : Prop := ∃ C ∈ H, separates C q

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ

def hasTriple (H : Hierarchy) (t : Triple) : Prop :=
  ∃ C ∈ H, t.a ∈ C ∧ t.b ∈ C ∧ t.c ∉ C

def options (q : Quartet) (r : ℕ) (s : Bool) : Finset Triple := by
  classical
  exact if q.a = r then {⟨q.c,q.d,q.b⟩}
    else if q.b = r then {⟨q.c,q.d,q.a⟩}
    else if q.c = r then {⟨q.a,q.b,q.d⟩}
    else if q.d = r then {⟨q.a,q.b,q.c⟩}
    else if s then {⟨q.a,q.b,q.c⟩, ⟨q.a,q.b,q.d⟩}
    else {⟨q.c,q.d,q.a⟩, ⟨q.c,q.d,q.b⟩}

def exceptional (r : ℕ) (Q : Finset Quartet) := Q.filter fun q => r ∉ q.taxa

theorem rooted_alternatives (X : Labels) (r : ℕ) (H : Hierarchy) (q : Quartet)
    (ht : Tree (X.erase r) H) :
    displays H q ↔ ∃ b, ∀ t ∈ options q r b, hasTriple H t := by
  have hanchor (C : Labels) (hC : C ∈ H) : r ∉ C := by
    intro hrC
    exact Finset.notMem_erase r X ((ht.2.2.2.1 C hC).2 hrC)
  have combine (a b c d : ℕ) :
      (hasTriple H ⟨a, b, c⟩ ∧ hasTriple H ⟨a, b, d⟩) ↔
        ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C := by
    constructor
    · rintro ⟨⟨A, hA, haA, hbA, hcA⟩, ⟨B, hB, haB, hbB, hdB⟩⟩
      rcases ht.2.2.2.2 A hA B hB with hdis | hAB | hBA
      · exact (Finset.disjoint_left.mp hdis haA haB).elim
      · exact ⟨A, hA, haA, hbA, hcA, fun hdA => hdB (hAB hdA)⟩
      · exact ⟨B, hB, haB, hbB, fun hcB => hcA (hBA hcB), hdB⟩
    · rintro ⟨C, hC, ha, hb, hc, hd⟩
      exact ⟨⟨C, hC, ha, hb, hc⟩, ⟨C, hC, ha, hb, hd⟩⟩
  have anchored (u v w : ℕ) :
      (∃ C ∈ H, (r ∈ C ∧ w ∈ C ∧ u ∉ C ∧ v ∉ C) ∨
        (u ∈ C ∧ v ∈ C ∧ r ∉ C ∧ w ∉ C)) ↔ hasTriple H ⟨u, v, w⟩ := by
    constructor
    · rintro ⟨C, hC, hc | hc⟩
      · exact ((hanchor C hC) hc.1).elim
      · exact ⟨C, hC, hc.1, hc.2.1, hc.2.2.2⟩
    · rintro ⟨C, hC, hu, hv, hw⟩
      exact ⟨C, hC, Or.inr ⟨hu, hv, hanchor C hC, hw⟩⟩
  have bchoices (T : Bool → Prop) : (∃ b, T b) ↔ T false ∨ T true := by
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inl hb
      · exact Or.inr hb
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  by_cases ha : q.a = r
  · simpa [options, ha, displays, separates] using anchored q.c q.d q.b
  by_cases hb : q.b = r
  · simpa [options, ha, hb, displays, separates, and_comm, and_left_comm] using anchored q.c q.d q.a
  by_cases hc : q.c = r
  · simpa [options, ha, hb, hc, displays, separates, or_comm] using anchored q.a q.b q.d
  by_cases hd : q.d = r
  · simpa [options, ha, hb, hc, hd, displays, separates, or_comm, and_comm, and_left_comm, and_assoc] using
      anchored q.a q.b q.c
  simp [options, ha, hb, hc, hd, bchoices, combine, displays, separates, exists_or, and_or_left, or_comm]

theorem branch_count (r : ℕ) (Q : Finset Quartet) :
    Nat.card ({q // q ∈ exceptional r Q} → Bool) = 2 ^ (exceptional r Q).card := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp

end UniqueSupertree
