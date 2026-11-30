import GoodForest.Optimization
import GoodForest.Models

namespace GoodForest
open SimpleGraph

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem roots_independent (C : I → Finset X) : Independent (starProfile C) roots := by
  rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩
  simp [starProfile]

theorem star_core_iff_cover (C : I → Finset X) (B : Finset I) :
    ((starProfile C).induce (selectedCore B)).Connected ↔ Covers C B := by
  classical
  let r : selectedCore (X := X) B := ⟨Sum.inr none, by trivial⟩
  constructor
  · intro hc x
    let v : selectedCore (X := X) B := ⟨Sum.inr (some x), by trivial⟩
    have hvr : v ≠ r := by intro h; have := congrArg Subtype.val h; simp [v, r] at this
    obtain ⟨y, hy⟩ := (hc v r).nonempty_neighborSet_left hvr
    rcases y with ⟨y, hys⟩
    cases y with
    | inl i => exact ⟨i, hys, hy⟩
    | inr o => cases o <;> simp [starProfile, v] at hy
  · intro hcov
    have reach : ∀ v : selectedCore (X := X) B,
        ((starProfile C).induce (selectedCore B)).Reachable v r := by
      rintro ⟨v, hv⟩
      cases v with
      | inl i =>
        apply SimpleGraph.Adj.reachable
        trivial
      | inr o =>
        cases o with
        | none => exact SimpleGraph.Reachable.rfl
        | some x =>
          obtain ⟨i, hi, hxi⟩ := hcov x
          let u : selectedCore (X := X) B := ⟨Sum.inl i, hi⟩
          have hxu : ((starProfile C).induce (selectedCore B)).Adj
              ⟨Sum.inr (some x), hv⟩ u := hxi
          have hur : ((starProfile C).induce (selectedCore B)).Adj u r := by trivial
          exact hxu.reachable.trans hur.reachable
    exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨r⟩ }

theorem star_connected [Fintype I] (C : I → Finset X)
    (hc : ∀ x, ∃ i, x ∈ C i) : (starProfile C).Connected := by
  let r : I ⊕ Option X := Sum.inr none
  have reach : ∀ v, (starProfile C).Reachable v r := by
    intro v
    cases v with
    | inl i => exact (show (starProfile C).Adj (Sum.inl i) r by trivial).reachable
    | inr o =>
      cases o with
      | none => exact SimpleGraph.Reachable.rfl
      | some x =>
        obtain ⟨i, hxi⟩ := hc x
        exact (show (starProfile C).Adj (Sum.inr (some x)) (Sum.inl i) from hxi).reachable.trans
          (show (starProfile C).Adj (Sum.inl i) r by trivial).reachable
  exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨r⟩ }

/-- Exact reduction in both directions, before making any complexity assumption. -/
theorem star_leaf_budget_iff_cover (C : I → Finset X) (B : Finset I)
    (hc : ∀ x, ∃ i, x ∈ C i) :
    (∃ T, SpanningTree (starProfile C) T ∧ ∀ i, i ∉ B → Leaf T (Sum.inl i))
      ↔ Covers C B := by
  classical
  let L : Set (I ⊕ Option X) := {v | ∃ i, v = Sum.inl i ∧ i ∉ B}
  have hi : Independent (starProfile C) L := by
    rintro u ⟨i, rfl, _⟩ v ⟨j, rfl, _⟩
    simp [starProfile]
  have hn : Lᶜ.Nonempty := ⟨Sum.inr none, by simp [L]⟩
  have hG : (starProfile C).Connected := by
    let r : I ⊕ Option X := Sum.inr none
    have reach : ∀ v, (starProfile C).Reachable v r := by
      intro v
      cases v with
      | inl i => exact (show (starProfile C).Adj (Sum.inl i) r by trivial).reachable
      | inr o =>
        cases o with
        | none => exact SimpleGraph.Reachable.rfl
        | some x =>
          obtain ⟨i, hxi⟩ := hc x
          exact (show (starProfile C).Adj (Sum.inr (some x)) (Sum.inl i) from hxi).reachable.trans
            (show (starProfile C).Adj (Sum.inl i) r by trivial).reachable
    exact { preconnected := fun u v => (reach u).trans (reach v).symm, nonempty := ⟨r⟩ }
  have hset : Lᶜ = selectedCore B := by
    ext v
    cases v <;> simp [L, selectedCore]
  have h := leaf_criterion hG hi hn
  rw [hset, star_core_iff_cover] at h
  simpa [leafCapable, L] using h

theorem star_cardinality_reduction [Fintype I] (C : I → Finset X)
    (hc : ∀ x, ∃ i, x ∈ C i) (k : ℕ) :
    (∃ T, SpanningTree (starProfile C) T ∧ (internalRoots T).card ≤ k) ↔
      ∃ B : Finset I, B.card ≤ k ∧ Covers C B := by
  classical
  constructor
  · rintro ⟨T, hT, hk⟩
    refine ⟨internalRoots T, hk, (star_leaf_budget_iff_cover C _ hc).mp ?_⟩
    refine ⟨T, hT, ?_⟩
    intro i hi
    simpa [internalRoots] using hi
  · rintro ⟨B, hk, hcov⟩
    obtain ⟨T, hT, hleaf⟩ := (star_leaf_budget_iff_cover C B hc).mpr hcov
    refine ⟨T, hT, (Finset.card_le_card ?_).trans hk⟩
    intro i hi
    have hni : ¬ Leaf T (Sum.inl i) := (Finset.mem_filter.mp hi).2
    by_contra hn
    exact hni (hleaf i hn)

/-- A family of compatible binary two-leaf stars can force every root internal. -/
theorem singleton_cover_forces_all [Fintype I] (B : Finset I)
    (hc : Covers (fun i : I => ({i} : Finset I)) B) : B = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨i, hi, hxi⟩ := hc x
  have : x = i := Finset.mem_singleton.mp hxi
  exact this.symm ▸ hi

theorem singleton_profiles_no_good_roots [Fintype I]
    {T : SimpleGraph (I ⊕ Option I)}
    (hT : SpanningTree (starProfile (fun i : I => ({i} : Finset I))) T) :
    ∀ i, ¬ Leaf T (Sum.inl i) := by
  classical
  have hcov : ∀ x : I, ∃ i, x ∈ ({i} : Finset I) := fun x => ⟨x, by simp⟩
  have hc : Covers (fun i : I => ({i} : Finset I)) (internalRoots T) := by
    apply (star_leaf_budget_iff_cover _ _ hcov).mp
    refine ⟨T, hT, ?_⟩
    intro i hi
    simpa [internalRoots] using hi
  have he := singleton_cover_forces_all (internalRoots T) hc
  intro i
  have hi : i ∈ internalRoots T := he.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end GoodForest
