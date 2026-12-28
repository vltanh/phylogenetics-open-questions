module

public import MutationHierarchy.Defs

@[expose] public section

namespace MutationHierarchy

variable {V E G N : Type} [DecidableEq E]

theorem parent_contribution (P : V → Finset V) (H : V → Finset E) (v : V) :
    newEvents P H v ∪ (P v).biUnion (fun p => H v ∩ H p) = H v := by
  classical
  ext e
  simp only [newEvents, parental, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · rintro (⟨he, _⟩ | ⟨p, _, he, _⟩) <;> exact he
  · intro he
    by_cases shared : ∃ p ∈ P v, e ∈ H p
    · obtain ⟨p, hp, hpe⟩ := shared
      exact Or.inr ⟨p, hp, he, hpe⟩
    · exact Or.inl ⟨he, shared⟩

omit [DecidableEq E] in
theorem code_agreement (E₀ : G ↪ Finset E) (base : Set V) (a b : V → G) :
    Agrees base (fun v => E₀ (a v)) (fun v => E₀ (b v)) ↔ Agrees base a b := by
  constructor
  · intro h v hv
    exact E₀.injective (h v hv)
  · intro h v hv
    exact congrArg E₀ (h v hv)

theorem known_network_transfer (P : V → Finset V) (r : V) (E₀ : G ↪ Finset E)
    (base : Set V)
    (binaryUnique : ∀ x y : V → Finset E, EventModel P r x → EventModel P r y → Agrees base x y → x = y)
    (a b : V → G) (ha : StateModel P r E₀ a) (hb : StateModel P r E₀ b)
    (hab : Agrees base a b) : a = b := by
  have h := binaryUnique _ _ ha hb (fun v hv => congrArg E₀ (hab v hv))
  exact funext (fun v => E₀.injective (congrFun h v))

theorem exact_decode_test (P : V → Finset V) (r : V) (E₀ : G ↪ Finset E)
    (carriers : V → Finset E) (valid : EventModel P r carriers) :
    (∀ v, carriers v ∈ Set.range E₀) ↔
      ∃! g : V → G, StateModel P r E₀ g ∧ IsDecoded E₀ carriers g := by
  constructor
  · intro image
    choose g entries using image
    have decoded : IsDecoded E₀ carriers g := entries
    have family : (fun v => E₀ (g v)) = carriers := funext entries
    have model : StateModel P r E₀ g := by
      unfold StateModel
      rwa [family]
    refine ⟨g, ⟨model, decoded⟩, ?_⟩
    intro other h
    exact funext (fun v => E₀.injective ((h.2 v).trans (decoded v).symm))
  · rintro ⟨g, ⟨_, decoded⟩, _⟩ v
    exact ⟨g v, decoded v⟩

omit [DecidableEq E] in
theorem topology_transfer (E₀ : G ↪ Finset E) (base : Set V)
    (binaryAdmissible : N → (V → Finset E) → Prop) (equiv : N → N → Prop)
    (unique : ∀ n₁ n₂ x y, binaryAdmissible n₁ x → binaryAdmissible n₂ y →
      Agrees base x y → equiv n₁ n₂)
    (n₁ n₂ : N) (a b : V → G) (ha : binaryAdmissible n₁ (fun v => E₀ (a v)))
    (hb : binaryAdmissible n₂ (fun v => E₀ (b v))) (h : Agrees base a b) :
    equiv n₁ n₂ := by
  exact unique n₁ n₂ _ _ ha hb (fun v hv => congrArg E₀ (h v hv))

theorem unordered_obstruction :
    firstTree ≠ secondTree ∧
    Fresh 0 firstTree alphabetHistory ∧ Fresh 0 secondTree alphabetHistory ∧
    Fresh 0 firstTree alternateHistory ∧ Agrees sampled alphabetHistory alternateHistory ∧
    alphabetHistory ≠ alternateHistory ∧
    (∀ v : Fin 5, alphabetHistory (firstTree v) ≤ alphabetHistory v ∧
      alphabetHistory (secondTree v) ≤ alphabetHistory v ∧
      alternateHistory (firstTree v) ≤ alternateHistory v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    have at_three := congrFun eq (3 : Fin 5)
    exact (by decide : firstTree 3 ≠ secondTree 3) at_three
  · unfold Fresh
    decide +kernel
  · unfold Fresh
    decide +kernel
  · unfold Fresh
    decide +kernel
  · change ∀ v : Fin 5, v ≠ 1 → alphabetHistory v = alternateHistory v
    decide +kernel
  · intro eq
    have at_one := congrFun eq (1 : Fin 5)
    exact (by decide : alphabetHistory 1 ≠ alternateHistory 1) at_one
  · decide +kernel

theorem obstruction_literal_steps :
    ∀ v : Fin 5,
      LiteralStep (alphabetHistory (firstTree v)) (alphabetHistory v) ∧
      LiteralStep (alphabetHistory (secondTree v)) (alphabetHistory v) ∧
      LiteralStep (alternateHistory (firstTree v)) (alternateHistory v) := by
  unfold LiteralStep
  decide +kernel

theorem obstruction_no_relabeling :
    ¬ ∃ f : Fin 5 ≃ Fin 5, (∀ v ∈ sampled, f v = v) ∧
      (∀ v, f (firstTree v) = secondTree (f v)) := by
  rintro ⟨f, fixes, edges⟩
  have root_fixed : f 0 = 0 := fixes 0 (by simp [sampled])
  have leaf_fixed : f 3 = 3 := fixes 3 (by simp [sampled])
  have parent := edges 3
  have p_first : firstTree 3 = 1 := by decide
  have p_second : secondTree 3 = 0 := by decide
  rw [leaf_fixed, p_first, p_second, ← root_fixed] at parent
  exact (by decide : (1 : Fin 5) ≠ 0) (f.injective parent)

end MutationHierarchy
