import MissingSeparators.Graph

namespace MissingSeparators

open Finset

variable {q r : ℕ}

theorem chooseVertex_injective (σ : Fin q → Bool) :
    Function.Injective (chooseVertex (r := r) σ) := by
  intro i j h
  unfold chooseVertex at h
  split_ifs at h <;> simp_all [coreVertex]

theorem mem_choice_marker (σ : Fin q → Bool) (j : Fin r) :
    markerZero j ∈ choiceSet σ := by
  exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)

theorem mem_choice_vertex (σ : Fin q → Bool) (i : Fin q) :
    chooseVertex (r := r) σ i ∈ choiceSet σ := by
  exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)

theorem mem_choice_left (σ : Fin q → Bool) (i : Fin q) :
    coreVertex (.left i) ∈ choiceSet (r := r) σ ↔ σ i = false := by
  constructor
  · intro h
    rcases mem_union.mp h with hz | hc
    · rcases mem_image.mp hz with ⟨j, _, hj⟩
      simp [markerZero, coreVertex] at hj
    · rcases mem_image.mp hc with ⟨j, _, hj⟩
      unfold chooseVertex at hj
      split_ifs at hj with hb
      · simp [coreVertex] at hj
      · have hji : j = i := by simpa [coreVertex] using hj
        subst j
        cases hval : σ i <;> simp_all
  · intro hi
    simpa [chooseVertex, hi] using mem_choice_vertex (r := r) σ i

theorem mem_choice_right (σ : Fin q → Bool) (i : Fin q) :
    coreVertex (.right i) ∈ choiceSet (r := r) σ ↔ σ i = true := by
  constructor
  · intro h
    rcases mem_union.mp h with hz | hc
    · rcases mem_image.mp hz with ⟨j, _, hj⟩
      simp [markerZero, coreVertex] at hj
    · rcases mem_image.mp hc with ⟨j, _, hj⟩
      unfold chooseVertex at hj
      split_ifs at hj with hb
      · have hji : j = i := by simpa [coreVertex] using hj
        simpa [hji] using hb
      · simp [coreVertex] at hj
  · intro hi
    simpa [chooseVertex, hi] using mem_choice_vertex (r := r) σ i

theorem terminals_outside (σ : Fin q → Bool) :
    coreVertex .source ∉ choiceSet (r := r) σ ∧
      coreVertex .sink ∉ choiceSet (r := r) σ := by
  constructor <;> intro h <;> rcases mem_union.mp h with h | h
  all_goals
    rcases mem_image.mp h with ⟨j, _, hj⟩
    solve
    | simp [markerZero, coreVertex] at hj
    | unfold chooseVertex at hj
      split_ifs at hj <;> simp [coreVertex] at hj

theorem choice_separates (hq : 0 < q) (σ : Fin q → Bool) :
    Separates q r (choiceSet σ) := by
  apply (separates_iff hq _).mpr
  refine ⟨(terminals_outside σ).1, (terminals_outside σ).2,
    mem_choice_marker σ, ?_⟩
  intro i
  cases h : σ i with
  | false => exact Or.inl ((mem_choice_left σ i).mpr h)
  | true => exact Or.inr ((mem_choice_right σ i).mpr h)

theorem choice_minimal (hq : 0 < q) (σ : Fin q → Bool) :
    MinimalST q r (choiceSet σ) := by
  refine ⟨choice_separates hq σ, ?_⟩
  intro T hsub hsep
  rcases (separates_iff hq T).mp hsep with ⟨_, _, hz, hh⟩
  apply le_antisymm hsub
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · rcases mem_image.mp hv with ⟨j, _, rfl⟩
    exact hz j
  · rcases mem_image.mp hv with ⟨i, _, rfl⟩
    rcases hh i with ha | hb
    · have hi := (mem_choice_left σ i).mp (hsub ha)
      simpa [chooseVertex, hi] using ha
    · have hi := (mem_choice_right σ i).mp (hsub hb)
      simpa [chooseVertex, hi] using hb

theorem minimal_iff_choice (hq : 0 < q) (S : Finset (Vertex q r)) :
    MinimalST q r S ↔ ∃ σ : Fin q → Bool, S = choiceSet σ := by
  constructor
  · intro h
    rcases (separates_iff hq S).mp h.1 with ⟨_, _, hz, hh⟩
    let σ : Fin q → Bool := fun i => if coreVertex (.left i) ∈ S then false else true
    have hsub : choiceSet σ ⊆ S := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · rcases mem_image.mp hv with ⟨j, _, rfl⟩
        exact hz j
      · rcases mem_image.mp hv with ⟨i, _, rfl⟩
        by_cases hi : coreVertex (.left i) ∈ S
        · simpa [chooseVertex, σ, hi] using hi
        · have hb : coreVertex (.right i) ∈ S := (hh i).resolve_left hi
          simpa [chooseVertex, σ, hi] using hb
    exact ⟨σ, (h.2 _ hsub (choice_separates hq σ)).symm⟩
  · rintro ⟨σ, rfl⟩
    exact choice_minimal hq σ

private theorem chosen_state (σ : Fin q → Bool) (v : Vertex q r)
    (hv : v ∈ choiceSet σ) :
    v.2 = match v.1 with | .inl _ => true | .inr _ => false := by
  rcases mem_union.mp hv with hv | hv
  · rcases mem_image.mp hv with ⟨j, _, rfl⟩
    rfl
  · rcases mem_image.mp hv with ⟨i, _, rfl⟩
    unfold chooseVertex
    split_ifs <;> rfl

theorem choice_legal (σ : Fin q → Bool) : Legal (choiceSet (r := r) σ) := by
  intro u hu v hv hc
  apply Prod.ext hc
  rw [chosen_state σ u hu, chosen_state σ v hv, hc]

theorem choice_card (σ : Fin q → Bool) : (choiceSet (r := r) σ).card = r + q := by
  have hd : Disjoint
      ((univ : Finset (Fin r)).image (markerZero (q := q)))
      ((univ : Finset (Fin q)).image (chooseVertex (r := r) σ)) := by
    apply disjoint_left.mpr
    intro v hz hc
    rcases mem_image.mp hz with ⟨j, _, hj⟩
    rcases mem_image.mp hc with ⟨i, _, hi⟩
    have h := hj.trans hi.symm
    unfold chooseVertex at h
    split_ifs at h <;> simp [markerZero, coreVertex] at h
  have hz : Function.Injective (markerZero (q := q) (r := r)) := by
    intro i j h
    simpa [markerZero] using h
  rw [choiceSet, card_union_of_disjoint hd, card_image_of_injective _ hz,
    card_image_of_injective _ (chooseVertex_injective σ)]
  simp

theorem choiceSet_injective : Function.Injective (choiceSet (q := q) (r := r)) := by
  intro σ τ h
  funext i
  have he : σ i = true ↔ τ i = true := by
    rw [← mem_choice_right σ i, ← mem_choice_right τ i, h]
  cases hs : σ i <;> cases ht : τ i <;> simp_all

theorem choice_family_card (q r : ℕ) : (choiceFamily q r).card = 2 ^ q := by
  rw [choiceFamily, card_image_of_injective _ choiceSet_injective]
  simp

theorem minimal_iff_mem_family (hq : 0 < q) (S : Finset (Vertex q r)) :
    MinimalST q r S ↔ S ∈ choiceFamily q r := by
  rw [minimal_iff_choice hq]
  simp [choiceFamily, eq_comm]

theorem minimal_is_legal_and_size (hq : 0 < q) (S : Finset (Vertex q r))
    (hS : MinimalST q r S) : Legal S ∧ S.card = r + q ∧
      S.card < Fintype.card (Character q r) := by
  obtain ⟨σ, rfl⟩ := (minimal_iff_choice hq S).mp hS
  refine ⟨choice_legal σ, choice_card σ, ?_⟩
  rw [choice_card, card_characters]
  omega

theorem enumeration_output_bound (hq : 0 < q) (L : List (Finset (Vertex q r)))
    (hL : ∀ S, MinimalST q r S → S ∈ L) : 2 ^ q ≤ L.length := by
  have hsub : choiceFamily q r ⊆ L.toFinset := by
    intro S hS
    exact List.mem_toFinset.mpr (hL S ((minimal_iff_mem_family hq S).mpr hS))
  calc
    2 ^ q = (choiceFamily q r).card := (choice_family_card q r).symm
    _ ≤ L.toFinset.card := card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le _

end MissingSeparators
