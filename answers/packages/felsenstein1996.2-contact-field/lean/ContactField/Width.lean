module

public import ContactField.Defs

public section

namespace ContactField

variable {V H : Type} [DecidableEq V]

private def CliqueScope (adjacent : V → V → Bool) (f : Factor V H) : Prop :=
  ∀ j ∈ f.scope, ∀ k ∈ f.scope, j ≠ k → adjacent j k = true

private theorem mem_fold_union (fs : List (Factor V H)) (s : Finset V) (j : V) :
    j ∈ fs.foldl (fun acc f => acc ∪ f.scope) s ↔ j ∈ s ∨ ∃ f ∈ fs, j ∈ f.scope := by
  induction fs generalizing s with
  | nil => simp
  | cons f rest ih =>
    rw [List.foldl_cons, ih, Finset.mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private theorem joint_neighbors (adjacent : V → V → Bool) (i : V) (factors : List (Factor V H))
    (cliques : ∀ f ∈ factors, CliqueScope adjacent f) {j : V}
    (mem : j ∈ jointScope i factors) (ne : j ≠ i) :
    adjacent i j = true ∧ adjacent j i = true := by
  unfold jointScope at mem
  rcases (mem_fold_union _ _ _).mp mem with hj | ⟨f, hf, hj⟩
  · exact False.elim (ne (Finset.mem_singleton.mp hj))
  · obtain ⟨hfs, hfi⟩ := List.mem_filter.mp hf
    have hi : i ∈ f.scope := of_decide_eq_true hfi
    exact ⟨cliques f hfs i hi j hj ne.symm, cliques f hfs j hj i hi ne⟩

private theorem eliminates_cliques [Fintype H] (adjacent : V → V → Bool)
    (i : V) (factors : List (Factor V H))
    (cliques : ∀ f ∈ factors, CliqueScope adjacent f) :
    ∀ f ∈ eliminate i factors, CliqueScope (fillAndDelete adjacent i) f := by
  intro f hf j hj k hk hjk
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hki, hk⟩ := Finset.mem_erase.mp hk
    have h₁ := (joint_neighbors adjacent i factors cliques hj hji).2
    have h₂ := (joint_neighbors adjacent i factors cliques hk hki).1
    simp [fillAndDelete, hji, hki, hjk, h₁, h₂]
  · obtain ⟨hm, hn⟩ := List.mem_filter.mp hf
    have hfi : i ∉ f.scope := of_decide_eq_true hn
    have hji : j ≠ i := fun he => hfi (he ▸ hj)
    have hki : k ≠ i := fun he => hfi (he ▸ hk)
    simp [fillAndDelete, hji, hki, hjk, cliques f hm j hj k hk hjk]

private theorem joint_card_bound [Fintype V] (adjacent : V → V → Bool)
    (i : V) (factors : List (Factor V H))
    (cliques : ∀ f ∈ factors, CliqueScope adjacent f) :
    (jointScope i factors).card ≤ (Finset.univ.filter (fun j => adjacent i j = true)).card + 1 := by
  have subset : jointScope i factors ⊆ insert i (Finset.univ.filter fun j => adjacent i j = true) := by
    intro j hj
    by_cases he : j = i
    · simp [he]
    · simpa [he] using (joint_neighbors adjacent i factors cliques hj he).1
  exact (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)

private theorem trace_width {V H : Type} [DecidableEq V] [Fintype V] [Fintype H]
    (adjacent : V → V → Bool) (order : List V) (factors : List (Factor V H))
    (cliques : ∀ f ∈ factors, CliqueScope adjacent f) :
    ∀ step ∈ eliminationTrace order factors, step.2 ≤ inducedWidth adjacent order + 1 := by
  induction order generalizing adjacent factors with
  | nil => simp [eliminationTrace]
  | cons i rest ih =>
    intro step hs
    simp only [eliminationTrace, List.mem_cons] at hs
    simp only [inducedWidth]
    rcases hs with rfl | hs
    · exact (joint_card_bound adjacent i factors cliques).trans
        (Nat.add_le_add_right (le_max_left _ _) _)
    · exact (ih _ _ (eliminates_cliques adjacent i factors cliques) step hs).trans
        (Nat.add_le_add_right (le_max_right _ _) _)

private theorem path_clique {n : ℕ} (contacts : Finset (Fin (n + 1) × Fin (n + 1)))
    (i : Fin n) (j k : Fin (n + 1)) (hj : j ∈ ({i.castSucc, i.succ} : Finset _))
    (hk : k ∈ ({i.castSucc, i.succ} : Finset _)) (hne : j ≠ k) :
    interactionGraph contacts j k = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp_all [interactionGraph]

private theorem data_cliques {n : ℕ} (m : Model n H) :
    ∀ f ∈ m.dataFactors, CliqueScope (interactionGraph m.contacts) f := by
  intro f hf
  simp only [Model.dataFactors, Model.priorFactors, List.mem_append, List.mem_cons,
    List.mem_ofFn, List.mem_map, Finset.mem_toList] at hf
  rcases hf with ((rfl | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨i, rfl⟩
  · simp [CliqueScope]
  · intro j hj k hk hne
    exact path_clique m.contacts i j k hj hk hne
  · intro j hj k hk hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp_all [interactionGraph]
  · simp [CliqueScope]

theorem factor_width {n : ℕ} {H : Type} [Fintype H]
    (m : Model n H) (order : List (Fin (n + 1))) (_complete : completeOrder order) :
    ∀ step ∈ eliminationTrace order m.dataFactors,
      step.2 ≤ inducedWidth (interactionGraph m.contacts) order + 1 :=
  trace_width _ _ _ (data_cliques m)

end ContactField
