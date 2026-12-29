module

public import SoftCluster.Defs

@[expose] public section

noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem compatible_refl (A : Finset α) : Compatible A A := Or.inl (fun _ h => h)

omit [DecidableEq α] in
theorem compatible_symm {A B : Finset α} (h : Compatible A B) : Compatible B A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

omit [DecidableEq α] in
theorem crossing_forces {A B C : Finset α} (hcross : Crosses A C)
    (hAB : A ⊆ B) (hBC : Compatible B C) : C ⊆ B := by
  rcases hBC with h | h | h
  · exact False.elim (hcross (Or.inl (hAB.trans h)))
  · exact h
  · exact False.elim (hcross (Or.inr (Or.inr (h.mono_left hAB))))

theorem crossing_grows {A C : Finset α} (h : Crosses A C) :
    A.card < (A ∪ C).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro heq
  have hCA : C ⊆ A := by
    rw [heq]
    exact Finset.subset_union_right
  exact h (Or.inr (Or.inl hCA))

theorem advance_contains (F : Finset (Finset α)) (A : Finset α) :
    A ⊆ advance F A := by
  classical
  unfold advance
  split_ifs
  · exact Finset.subset_union_left
  · exact fun _ h => h

theorem advance_least (F : Finset (Finset α)) (A B : Finset α)
    (hB : Stable F B) (hAB : A ⊆ B) : advance F A ⊆ B := by
  classical
  unfold advance
  split_ifs with h
  · have hc := Classical.choose_spec h
    exact Finset.union_subset hAB (crossing_forces hc.2 hAB (hB _ hc.1))
  · exact hAB

theorem advance_fixed (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) : advance F A = A := by
  classical
  have hn : ¬∃ C, C ∈ F ∧ Crosses A C := by
    rintro ⟨C, hC, hc⟩
    exact hc (hA C hC)
  simp [advance, hn]

theorem advance_strict (F : Finset (Finset α)) (A : Finset α)
    (hA : ¬ Stable F A) : A.card < (advance F A).card := by
  classical
  have he : ∃ C, C ∈ F ∧ Crosses A C := by
    by_contra hn
    apply hA
    intro C hC
    by_contra hc
    exact hn ⟨C, hC, hc⟩
  rw [advance, dite_eq_left he]
  exact crossing_grows (Classical.choose_spec he).2

theorem closureFuel_fixed (F : Finset (Finset α)) (A : Finset α)
    (hA : Stable F A) (k : ℕ) : closureFuel F k A = A := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [closureFuel, advance_fixed F A hA, ih]

theorem closureFuel_contains (F : Finset (Finset α)) (k : ℕ) (A : Finset α) :
    A ⊆ closureFuel F k A := by
  induction k generalizing A with
  | zero => exact fun _ h => h
  | succ k ih => exact (advance_contains F A).trans (ih (advance F A))

theorem closureFuel_least (F : Finset (Finset α)) (k : ℕ) (A B : Finset α)
    (hB : Stable F B) (hAB : A ⊆ B) : closureFuel F k A ⊆ B := by
  induction k generalizing A with
  | zero => exact hAB
  | succ k ih => exact ih (advance F A) (advance_least F A B hB hAB)

theorem closureFuel_terminates [Fintype α] (F : Finset (Finset α))
    (k : ℕ) (A : Finset α) (hbudget : Fintype.card α ≤ k + A.card) :
    Stable F (closureFuel F k A) := by
  induction k generalizing A with
  | zero =>
    change Stable F A
    by_contra hA
    have hg := advance_strict F A hA
    have hb := Finset.card_le_univ (advance F A)
    omega
  | succ k ih =>
    by_cases hA : Stable F A
    · simpa only [closureFuel_fixed F A hA] using hA
    · change Stable F (closureFuel F k (advance F A))
      apply ih
      have hg := advance_strict F A hA
      omega

/-- The output is exactly the least input-compatible superset, with no size restriction. -/
theorem closure_spec [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    A ⊆ close F A ∧ Stable F (close F A) ∧
      ∀ B, Stable F B → A ⊆ B → close F A ⊆ B := by
  refine ⟨closureFuel_contains F _ A, ?_, ?_⟩
  · exact closureFuel_terminates F _ A (by omega)
  · intro B hB hAB
    exact closureFuel_least F _ A B hB hAB

theorem closure_idempotent [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    close F (close F A) = close F A := by
  exact closureFuel_fixed F _ (closure_spec F A).2.1 _

theorem closure_monotone [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (hAB : A ⊆ B) : close F A ⊆ close F B := by
  exact (closure_spec F A).2.2 _ (closure_spec F B).2.1
    (hAB.trans (closure_spec F B).1)

theorem inflate_bound (F : Finset (Finset α)) {A B D : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) (hD : Stable F D) (hAD : A ⊆ D) :
    B ⊆ D := by
  induction h with
  | refl => exact hAD
  | @tail B C hAB hBC ih =>
    cases hBC with
    | step E hE hcross =>
      exact Finset.union_subset ih (crossing_forces hcross ih (hD _ hE))

theorem inflate_contains (F : Finset (Finset α)) {A B : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) : A ⊆ B := by
  induction h with
  | refl => exact fun _ hx => hx
  | @tail B C hAB hBC ih =>
    cases hBC
    exact ih.trans Finset.subset_union_left

/-- Every completed legal run, regardless of scheduling, equals the canonical output. -/
theorem terminal_run_unique [Fintype α] (F : Finset (Finset α)) {A B : Finset α}
    (h : Relation.ReflTransGen (Inflate F) A B) (hB : Stable F B) : B = close F A := by
  apply Finset.Subset.antisymm
  · exact inflate_bound F h (closure_spec F A).2.1 (closure_spec F A).1
  · exact (closure_spec F A).2.2 B hB (inflate_contains F h)

theorem exists_distinct_of_card {A : Finset α} (hA : 2 ≤ A.card) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
  obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have hb : (A.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb⟩ := hb
  exact ⟨a, ha, b, (Finset.mem_erase.mp hb).2, Ne.symm (Finset.mem_erase.mp hb).1⟩

theorem pair_candidate_spec [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A) : Stable F A ∧ 2 ≤ A.card := by
  rcases hA with ⟨a, b, hab, rfl⟩
  refine ⟨(closure_spec F {a,b}).2.1, ?_⟩
  have hcard := Finset.card_le_card (closure_spec F {a,b}).1
  simpa [hab] using hcard

/-- Every inclusion-minimal nontrivial common soft cluster is the closure of any
pair of distinct taxa it contains. -/
theorem minimal_is_pair_closure [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : MinimalNontrivial F A) {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A = close F {a,b} := by
  apply Eq.symm
  have hp : PairCandidate F (close F {a,b}) := ⟨a,b,hab,rfl⟩
  exact hA.2.2 _ (pair_candidate_spec F hp).1 (pair_candidate_spec F hp).2
    ((closure_spec F {a,b}).2.2 A hA.1 (by simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb))

theorem minimal_candidates_exact [Fintype α] (F : Finset (Finset α)) (A : Finset α) :
    MinimalNontrivial F A ↔
      PairCandidate F A ∧ ∀ B, PairCandidate F B → B ⊆ A → B = A := by
  constructor
  · intro hA
    obtain ⟨a, ha, b, hb, hab⟩ := exists_distinct_of_card hA.2.1
    refine ⟨⟨a,b,hab,minimal_is_pair_closure F hA ha hb hab⟩, ?_⟩
    intro B hB hBA
    exact hA.2.2 B (pair_candidate_spec F hB).1 (pair_candidate_spec F hB).2 hBA
  · rintro ⟨hc, hminimal⟩
    refine ⟨(pair_candidate_spec F hc).1, (pair_candidate_spec F hc).2, ?_⟩
    intro B hB hsize hBA
    obtain ⟨a, ha, b, hb, hab⟩ := exists_distinct_of_card hsize
    have hp : PairCandidate F (close F {a,b}) := ⟨a,b,hab,rfl⟩
    have hpB : close F {a,b} ⊆ B :=
      (closure_spec F {a,b}).2.2 B hB (by simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb)
    have heq := hminimal _ hp (hpB.trans hBA)
    exact Finset.Subset.antisymm hBA (by simpa only [heq] using hpB)

/-- Selecting a smallest pair closure gives a globally minimum nontrivial compatible set. -/
theorem minimum_candidates_exact [Fintype α] (F : Finset (Finset α)) {A : Finset α}
    (hA : PairCandidate F A)
    (hmin : ∀ B, PairCandidate F B → A.card ≤ B.card) : MinimumNontrivial F A := by
  refine ⟨(pair_candidate_spec F hA).1, (pair_candidate_spec F hA).2, ?_⟩
  intro B hB hsize
  obtain ⟨a, ha, b, hb, hab⟩ := exists_distinct_of_card hsize
  have hp : PairCandidate F (close F {a,b}) := ⟨a,b,hab,rfl⟩
  have hpB := (closure_spec F {a,b}).2.2 B hB (by simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb)
  exact (hmin _ hp).trans (Finset.card_le_card hpB)

end SoftCluster
