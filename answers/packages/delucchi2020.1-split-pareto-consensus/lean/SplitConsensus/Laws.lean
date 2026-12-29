import SplitConsensus.Core

set_option autoImplicit false

namespace SplitConsensus
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem consensus_unanimity {I : Type*} [Nonempty I] (H : Family α) :
    consensus (fun _ : I => H) = H := by
  apply Set.ext
  intro A
  constructor
  · intro h
    obtain ⟨i, hi⟩ := no_invented_cluster (fun _ : I => H) h
    exact hi
  · intro h
    exact unanimous_cluster _ A (fun _ => h)

/-- Reordering and arbitrary duplication leave the result unchanged. -/
theorem consensus_reindex {I J : Type*} (f : J → I) (hf : Function.Surjective f)
    (P : I → Family α) : consensus (fun j => P (f j)) = consensus P := by
  apply Set.ext
  intro A
  change ((∀ j, A ∈ P (f j)) ∨
    (Small A ∧ (∃ j, A ∈ P (f j)) ∧ ∀ j, CutSupport (P (f j)) A)) ↔
    ((∀ i, A ∈ P i) ∨ (Small A ∧ (∃ i, A ∈ P i) ∧ ∀ i, CutSupport (P i) A))
  rw [← hf.forall (p := fun i => A ∈ P i), ← hf.exists (p := fun i => A ∈ P i),
    ← hf.forall (p := fun i => CutSupport (P i) A)]

/-- Independently adding clusters to every input can only add output clusters. -/
theorem consensus_monotone {I : Type*} (P Q : I → Family α)
    (h : ∀ i, Refines (P i) (Q i)) : Refines (consensus P) (consensus Q) := by
  intro A hA
  rcases hA with hall | ⟨hsmall, ⟨i, hi⟩, hcut⟩
  · exact Or.inl (fun i => h i (hall i))
  · refine Or.inr ⟨hsmall, ⟨i, h i hi⟩, ?_⟩
    intro j
    rcases hcut j with hj | hj
    · exact Or.inl (h j hj)
    · exact Or.inr (h j hj)

theorem map_compl {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Finset α) :
    Aᶜ.map e.toEmbedding = (A.map e.toEmbedding)ᶜ := by
  ext b
  simp only [Finset.mem_map_equiv, Finset.mem_compl]

@[simp] theorem mem_rename {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (H : Family α) (B : Finset β) :
    B ∈ rename e H ↔ B.map e.symm.toEmbedding ∈ H := Iff.rfl

theorem rename_is_tree {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) {H : Family α} (hH : IsTree H) : IsTree (rename e H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [rename] using hH.empty_absent
  · simpa [rename] using hH.full_present
  · intro x
    simpa [rename] using hH.singleton_present (e.symm x)
  · intro A hA B hB
    have h := hH.laminar _ hA _ hB
    rcases h with h | h | h
    · exact Or.inl ((Finset.disjoint_map e.symm.toEmbedding).mp h)
    · exact Or.inr (Or.inl (Finset.map_subset_map.mp h))
    · exact Or.inr (Or.inr (Finset.map_subset_map.mp h))

@[simp] theorem cut_support_rename {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (H : Family α) (B : Finset β) :
    CutSupport (rename e H) B ↔ CutSupport H (B.map e.symm.toEmbedding) := by
  simp only [CutSupport, mem_rename, map_compl]

/-- Neutrality holds for every bijection between taxon sets, including different names. -/
theorem consensus_neutrality {β I : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : I → Family α) :
    rename e (consensus P) = consensus (fun i => rename e (P i)) := by
  apply Set.ext
  intro B
  have hsmall : Small (B.map e.symm.toEmbedding) ↔ Small B := by
    unfold Small
    rw [Finset.card_map, Fintype.card_congr e]
  simp only [mem_rename, mem_consensus, Selected, cut_support_rename, hsmall]

/-- Arbitrary nonempty batches may be summarized separately without any loss. -/
theorem consensus_batching {I : Type*} [Nonempty I]
    {J : I → Type*} [∀ i, Nonempty (J i)] (P : ∀ i, J i → Family α) :
    consensus (fun i => consensus (P i)) =
      consensus (fun z : Sigma J => P z.1 z.2) := by
  apply Set.ext
  intro A
  change A ∈ consensus (fun i => consensus (P i)) ↔
    A ∈ consensus (fun z : Sigma J => P z.1 z.2)
  let i := Classical.choice (inferInstance : Nonempty I)
  letI : Nonempty (Sigma J) := ⟨⟨i, Classical.choice (inferInstance : Nonempty (J i))⟩⟩
  by_cases hs : Small A
  · rw [mem_consensus_small (fun i => consensus (P i)) hs,
      mem_consensus_small (fun z : Sigma J => P z.1 z.2) hs]
    simp only [mem_consensus_small _ hs, cut_support_consensus]
    constructor
    · rintro ⟨⟨i, ⟨⟨j, hmem⟩, _⟩⟩, hcut⟩
      exact ⟨⟨⟨i, j⟩, hmem⟩, fun z => hcut z.1 z.2⟩
    · rintro ⟨⟨⟨i, j⟩, hmem⟩, hcut⟩
      exact ⟨⟨i, ⟨⟨j, hmem⟩, fun j => hcut ⟨i, j⟩⟩⟩,
        fun i j => hcut ⟨i, j⟩⟩
  · simp only [mem_consensus_large _ hs]
    constructor
    · intro h z
      exact h z.1 z.2
    · intro h i j
      exact h ⟨i, j⟩

theorem cut_support_pair (H K : Family α) (A : Finset α) :
    CutSupport (pair H K) A ↔ CutSupport H A ∧ CutSupport K A := by
  simp [pair, cut_support_consensus, Bool.forall_bool, and_comm]

theorem mem_pair_small (H K : Family α) {A : Finset α} (hs : Small A) :
    A ∈ pair H K ↔
      (A ∈ H ∨ A ∈ K) ∧ CutSupport H A ∧ CutSupport K A := by
  change A ∈ consensus (fun b : Bool => if b then H else K) ↔ _
  rw [mem_consensus_small _ hs]
  constructor
  · rintro ⟨⟨b, hb⟩, hcut⟩
    refine ⟨?_, by simpa using hcut true, by simpa using hcut false⟩
    cases b
    · exact Or.inr (by simpa using hb)
    · exact Or.inl (by simpa using hb)
  · rintro ⟨hmem, hH, hK⟩
    refine ⟨?_, ?_⟩
    · rcases hmem with h | h
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
    · intro b
      cases b
      · simpa using hK
      · simpa using hH

theorem mem_pair_large (H K : Family α) {A : Finset α} (hs : ¬Small A) :
    A ∈ pair H K ↔ A ∈ H ∧ A ∈ K := by
  change A ∈ consensus (fun b : Bool => if b then H else K) ↔ _
  rw [mem_consensus_large _ hs]
  simp [Bool.forall_bool, and_comm]

theorem pair_commutative (H K : Family α) : pair H K = pair K H := by
  apply Set.ext
  intro A
  change A ∈ pair H K ↔ A ∈ pair K H
  by_cases hs : Small A
  · simp only [mem_pair_small _ _ hs]
    tauto
  · simp only [mem_pair_large _ _ hs]
    exact and_comm

theorem pair_idempotent (H : Family α) : pair H H = H := by
  simpa [pair] using (consensus_unanimity (I := Bool) H)

theorem pair_associative (H K L : Family α) :
    pair (pair H K) L = pair H (pair K L) := by
  apply Set.ext
  intro A
  change A ∈ pair (pair H K) L ↔ A ∈ pair H (pair K L)
  by_cases hs : Small A
  · simp only [mem_pair_small _ _ hs, cut_support_pair]
    tauto
  · simp only [mem_pair_large _ _ hs]
    exact and_assoc

/-- In particular, adjoining a new tree requires only the stored current consensus. -/
theorem consensus_append {I J : Type*} [Nonempty I] [Nonempty J]
    (P : I → Family α) (Q : J → Family α) :
    consensus (Sum.elim P Q) = pair (consensus P) (consensus Q) := by
  apply Set.ext
  intro A
  change A ∈ consensus (Sum.elim P Q) ↔ A ∈ pair (consensus P) (consensus Q)
  by_cases hs : Small A
  · simp only [mem_consensus_small _ hs, mem_pair_small _ _ hs, cut_support_consensus,
      Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    tauto
  · simp only [mem_consensus_large _ hs, mem_pair_large _ _ hs,
      Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- The complete all-taxon guarantee, including the stronger cluster sandwich. -/
theorem main_guarantee {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) :
    IsTree (consensus P) ∧
      (∀ A, HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A) ∧
      (∀ A, (∀ i, A ∈ P i) → A ∈ consensus P) ∧
      (∀ A, A ∈ consensus P → ∃ i, A ∈ P i) := by
  exact ⟨consensus_is_tree P hP, exact_splits P,
    unanimous_cluster P, fun _ => no_invented_cluster P⟩

/-- The semilattice order induced by the constructed binary consensus. -/
theorem consensus_le_refl (H : Family α) : ConsensusLE H H := pair_idempotent H

theorem consensus_le_antisymm {H K : Family α}
    (h : ConsensusLE H K) (k : ConsensusLE K H) : H = K := by
  change pair H K = H at h
  change pair K H = K at k
  calc
    H = pair H K := h.symm
    _ = pair K H := pair_commutative H K
    _ = K := k

theorem consensus_le_trans {H K L : Family α}
    (h : ConsensusLE H K) (k : ConsensusLE K L) : ConsensusLE H L := by
  change pair H K = H at h
  change pair K L = K at k
  change pair H L = H
  calc
    pair H L = pair (pair H K) L := congrArg (fun R => pair R L) h.symm
    _ = pair H (pair K L) := pair_associative H K L
    _ = pair H K := congrArg (pair H) k
    _ = H := h

theorem pair_le_left (H K : Family α) : ConsensusLE (pair H K) H := by
  change pair (pair H K) H = pair H K
  calc
    pair (pair H K) H = pair H (pair K H) := pair_associative H K H
    _ = pair H (pair H K) := congrArg (pair H) (pair_commutative K H)
    _ = pair (pair H H) K := (pair_associative H H K).symm
    _ = pair H K := congrArg (fun R => pair R K) (pair_idempotent H)

theorem pair_le_right (H K : Family α) : ConsensusLE (pair H K) K := by
  change pair (pair H K) K = pair H K
  rw [pair_associative, pair_idempotent]

theorem pair_is_glb (H K L : Family α) :
    ConsensusLE L (pair H K) ↔ ConsensusLE L H ∧ ConsensusLE L K := by
  constructor
  · intro h
    exact ⟨consensus_le_trans h (pair_le_left H K),
      consensus_le_trans h (pair_le_right H K)⟩
  · rintro ⟨h, k⟩
    change pair L H = L at h
    change pair L K = L at k
    change pair L (pair H K) = L
    rw [← pair_associative, h, k]

end SplitConsensus
