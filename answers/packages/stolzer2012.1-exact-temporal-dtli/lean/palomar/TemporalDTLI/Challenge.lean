module

public import Mathlib

/-! # Temporal windows and the inherited bound for the Stolzer DTLI model -/

namespace TemporalDTLI

open scoped BigOperators

public noncomputable section

attribute [local instance] Classical.propDecidable

structure Transfer (Species : Type) where
  donorParent : Species
  recipientParent : Species
  donor : Species
  recipient : Species

variable {Species : Type}

abbrev Rank (S : Type) := S → ℕ

@[expose] def lower (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  max (ρ t.donorParent) (ρ t.recipientParent)

@[expose] def upper (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  min (ρ t.donor) (ρ t.recipient)

@[expose] def beforeEndpoints (ρ : Rank Species) (a b : Transfer Species) : Prop :=
  ρ a.donorParent < ρ b.donor ∧ ρ a.donorParent < ρ b.recipient ∧
    ρ a.recipientParent < ρ b.donor ∧ ρ a.recipientParent < ρ b.recipient

/-- Lemma 1, four timing arcs are equivalent to one window inequality. -/
theorem window_edges (ρ : Rank Species) (a b : Transfer Species) :
    beforeEndpoints ρ a b ↔ lower ρ a < upper ρ b := by
  sorry

@[expose] def Respects (ρ : Rank Species) (rel : Species → Species → Prop) : Prop :=
  ∀ a b, rel a b → ρ a < ρ b

@[expose] def Acyclic (rel : Species → Species → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen rel x x

/-- The all-species timing graph is acyclic exactly when a ranking exists. -/
theorem acyclic_rank [Fintype Species] (rel : Species → Species → Prop) :
    Acyclic rel ↔ ∃ ρ : Rank Species, Respects ρ rel := by
  sorry

/-- Relative ordering of the active species can be extended to the full order. -/
theorem active_rank_extends [Fintype Species] (anc : Species → Species → Prop)
    (ha : Acyclic anc) (active : Finset Species) (ρA : Rank Species)
    (hDistinct : ∀ s ∈ active, ∀ t ∈ active, ρA s = ρA t → s = t)
    (hOrder : ∀ s ∈ active, ∀ t ∈ active,
      Relation.TransGen anc s t → ρA s < ρA t) :
    ∃ ρ : Rank Species, Respects ρ anc ∧
      ∀ s ∈ active, ∀ t ∈ active, (ρ s < ρ t ↔ ρA s < ρA t) := by
  sorry

inductive History (Species : Type) where
  | leaf
  | fork (localCost : ℕ) (transfer : Option (Transfer Species))
      (left right : History Species)

@[expose] def allTransfers : History Species → List (Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      event.toList ++ allTransfers left ++ allTransfers right

@[expose] def ancestorTransfers : History Species → List (Transfer Species × Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      (event.toList.flatMap fun t => (allTransfers left ++ allTransfers right).map (t, ·)) ++
      ancestorTransfers left ++ ancestorTransfers right

/-- The use of option gives a sentinel earlier than every species rank. -/
@[expose] def early (bound : Option ℕ) (x : ℕ) : Prop :=
  ∀ b, bound = some b → b < x

@[expose] def pushBound (bound : Option ℕ) (x : ℕ) : Option ℕ :=
  some (max (bound.getD 0) x)

@[expose] def Admissible (ρ : Rank Species) (bound : Option ℕ) : History Species → Prop
  | .leaf => True
  | .fork _ none left right =>
      Admissible ρ bound left ∧ Admissible ρ bound right
  | .fork _ (some t) left right =>
      lower ρ t < upper ρ t ∧ early bound (upper ρ t) ∧
      Admissible ρ (pushBound bound (lower ρ t)) left ∧
      Admissible ρ (pushBound bound (lower ρ t)) right

/-- The inherited maximum summarizes every ancestor-transfer comparison. -/
theorem incoming_bound_equiv (ρ : Rank Species) (bound : Option ℕ) (h : History Species) :
    Admissible ρ bound h ↔
      (∀ t ∈ allTransfers h, lower ρ t < upper ρ t ∧ early bound (upper ρ t)) ∧
      (∀ pair ∈ ancestorTransfers h, lower ρ pair.1 < upper ρ pair.2) := by
  sorry

end

end TemporalDTLI
