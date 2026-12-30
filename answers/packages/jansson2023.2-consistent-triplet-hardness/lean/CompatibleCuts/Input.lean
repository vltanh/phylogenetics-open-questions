module

public import CompatibleCuts.Hierarchy

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem input_halves_disjoint (E : Finset (V × V)) (hE : SimpleEdges E) :
    Disjoint E (E.image Prod.swap) := by
  apply disjoint_left.mpr
  intro uv huv hrev
  obtain ⟨vu, hvu, heq⟩ := mem_image.mp hrev
  have hu := hE uv huv
  have hv := hE vu hvu
  subst uv
  exact (lt_asymm hu hv)

omit [Fintype V] [LinearOrder V] in
private theorem swap_injective : Function.Injective (Prod.swap : V × V → V × V) := by
  intro a b h
  simpa using congrArg Prod.swap h

omit [Fintype V] in
theorem inputTriplets_card (E : Finset (V × V)) (hE : SimpleEdges E) :
    (inputTriplets E).card = 2 * E.card := by
  rw [inputTriplets, card_union_of_disjoint (input_halves_disjoint E hE),
    card_image_of_injective _ swap_injective]
  omega

omit [Fintype V] in
theorem sum_inputTriplets (E : Finset (V × V)) (hE : SimpleEdges E)
    (f : V × V → ℕ) :
    ∑ e ∈ inputTriplets E, f e = ∑ e ∈ E, (f e + f e.swap) := by
  rw [inputTriplets, sum_union (input_halves_disjoint E hE),
    sum_image (fun a _ b _ h => swap_injective h), sum_add_distrib]

omit [Fintype V] in
theorem inputScore_eq_score (H : Hierarchy V) (E : Finset (V × V))
    (hE : SimpleEdges E) : inputScore H E = score H E := by
  exact sum_inputTriplets E hE (fun e => indicator (PrivateDisplay H e.1 e.2))

/-- The same explicit star of private cherries displays every input triplet. -/
theorem compatible_input (E : Finset (V × V)) (hE : SimpleEdges E)
    (hn : 2 ≤ Fintype.card V) :
    IsTree (starTree (id : V → V)) ∧
    (starTree (id : V → V)).card = Fintype.card V + 1 ∧
    ∀ e ∈ inputTriplets E, PrivateDisplay (starTree (id : V → V)) e.1 e.2 := by
  refine ⟨starTree_valid id (fun v => ⟨v, rfl⟩) hn,
    starTree_card id (fun v => ⟨v, rfl⟩) hn, ?_⟩
  intro e he
  rw [starTree_private_display]
  change e.1 ≠ e.2
  rcases mem_union.mp he with he | he
  · exact ne_of_lt (hE e he)
  · obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact Ne.symm (ne_of_lt (hE f hf))

omit [Fintype V] in
theorem occurrences_exact (E : Finset (V × V)) (hE : SimpleEdges E) (v : V) :
    occurrence E v false = 2 * degree E v ∧ occurrence E v true = degree E v := by
  classical
  constructor
  · unfold occurrence degree
    rw [sum_inputTriplets E hE, mul_sum]
    apply sum_congr rfl
    intro e _
    by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;>
      simp [indicator, h1, h2]
  · unfold occurrence degree
    rw [sum_inputTriplets E hE]
    apply sum_congr rfl
    intro e he
    have hne : e.1 ≠ e.2 := ne_of_lt (hE e he)
    by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;>
      simp_all [indicator]

omit [Fintype V] in
theorem bounded_occurrences (E : Finset (V × V)) (hE : SimpleEdges E)
    (hdeg : ∀ v, degree E v ≤ 3) (v : V) :
    occurrence E v false ≤ 6 ∧ occurrence E v true ≤ 3 := by
  rw [(occurrences_exact E hE v).1, (occurrences_exact E hE v).2]
  have := hdeg v
  omega

end CompatibleCuts
