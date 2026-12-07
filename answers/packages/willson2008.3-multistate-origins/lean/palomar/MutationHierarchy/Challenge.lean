module

public import MutationHierarchy.Defs

public section

set_option autoImplicit false

namespace MutationHierarchy

variable {V E G N : Type} [DecidableEq E]

theorem parent_contribution (P : V → Finset V) (H : V → Finset E) (v : V) :
    newEvents P H v ∪ (P v).biUnion (fun p => H v ∩ H p) = H v := by
  sorry

omit [DecidableEq E] in
theorem code_agreement (E₀ : G ↪ Finset E) (base : Set V) (a b : V → G) :
    Agrees base (fun v => E₀ (a v)) (fun v => E₀ (b v)) ↔ Agrees base a b := by
  sorry

theorem known_network_transfer (P : V → Finset V) (r : V) (E₀ : G ↪ Finset E)
    (base : Set V)
    (binaryUnique : ∀ x y : V → Finset E, EventModel P r x → EventModel P r y → Agrees base x y → x = y)
    (a b : V → G) (ha : StateModel P r E₀ a) (hb : StateModel P r E₀ b)
    (hab : Agrees base a b) : a = b := by
  sorry

theorem exact_decode_test (P : V → Finset V) (r : V) (E₀ : G ↪ Finset E)
    (carriers : V → Finset E) (valid : EventModel P r carriers) :
    (∀ v, carriers v ∈ Set.range E₀) ↔
      ∃! g : V → G, StateModel P r E₀ g ∧ IsDecoded E₀ carriers g := by
  sorry

omit [DecidableEq E] in
theorem topology_transfer (E₀ : G ↪ Finset E) (base : Set V)
    (binaryAdmissible : N → (V → Finset E) → Prop) (equiv : N → N → Prop)
    (unique : ∀ n₁ n₂ x y, binaryAdmissible n₁ x → binaryAdmissible n₂ y →
      Agrees base x y → equiv n₁ n₂)
    (n₁ n₂ : N) (a b : V → G) (ha : binaryAdmissible n₁ (fun v => E₀ (a v)))
    (hb : binaryAdmissible n₂ (fun v => E₀ (b v))) (h : Agrees base a b) :
    equiv n₁ n₂ := by
  sorry

theorem unordered_obstruction :
    firstTree ≠ secondTree ∧
    Fresh 0 firstTree alphabetHistory ∧ Fresh 0 secondTree alphabetHistory ∧
    Fresh 0 firstTree alternateHistory ∧ Agrees sampled alphabetHistory alternateHistory ∧
    alphabetHistory ≠ alternateHistory ∧
    (∀ v : Fin 5, alphabetHistory (firstTree v) ≤ alphabetHistory v ∧
      alphabetHistory (secondTree v) ≤ alphabetHistory v ∧
      alternateHistory (firstTree v) ≤ alternateHistory v) := by
  sorry

theorem obstruction_literal_steps :
    ∀ v : Fin 5,
      LiteralStep (alphabetHistory (firstTree v)) (alphabetHistory v) ∧
      LiteralStep (alphabetHistory (secondTree v)) (alphabetHistory v) ∧
      LiteralStep (alternateHistory (firstTree v)) (alternateHistory v) := by
  sorry

theorem obstruction_no_relabeling :
    ¬ ∃ f : Fin 5 ≃ Fin 5, (∀ v ∈ sampled, f v = v) ∧
      (∀ v, f (firstTree v) = secondTree (f v)) := by
  sorry

end MutationHierarchy
