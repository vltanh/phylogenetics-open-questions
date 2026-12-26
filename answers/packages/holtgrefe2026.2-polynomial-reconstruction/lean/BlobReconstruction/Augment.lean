module

public import BlobReconstruction.Inputs

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionProof
theorem rank_closure {X J : Type*} [DecidableEq X] (U A : Finset X)
    (rank : Finset X → ℕ) (h : Exposure U rank J)
    (sub : A ⊆ U) (large : 3 ≤ A.card)
    (stable : ∀ y ∈ U, rank (insert y A) ≤ rank A) :
    (∀ i, h.terminal i ∈ A) ∧ (∀ B ∈ h.pairs, (A ∩ B).Nonempty) ∧ rank A = rank U := by
  have conflict (y : X) (hy : y ∈ U) (out : y ∉ A)
      (hp : h.pinned (insert y A) y) : False := by
    have hm : (insert y A).erase y = A := by simp [out]
    have hs := h.loss _ (insert_subset hy sub) y (mem_insert_self ..) (by simpa [hm]) hp
    rw [hm] at hs
    exact hs.not_ge (stable y hy)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨i, hi⟩ := h.covered a (sub ha)
  have root : h.terminal i ∈ A := by
    by_contra ho
    apply conflict _ (h.valid i) ho
    exact h.cycle _ (insert_subset (h.valid i) sub)
      (large.trans (card_le_card (subset_insert ..))) i (mem_insert_self ..)
      a (mem_insert_of_mem ha) (by rintro e; exact ho (e.symm ▸ ha)) hi
  have terminals (j : J) : h.terminal j ∈ A := by
    induction h.connected i j with
    | refl => exact root
    | @tail b c _ edge ih =>
      by_contra ho
      apply conflict _ (h.valid c) ho
      exact h.overlap _ (insert_subset (h.valid c) sub) (large.trans
        (card_le_card (subset_insert ..))) b c edge (mem_insert_of_mem ih)
        (mem_insert_self ..) (by rintro e; exact ho (e ▸ ih))
  have pairs (B : Finset X) (hb : B ∈ h.pairs) : (A ∩ B).Nonempty := by
    by_contra ho
    obtain ⟨⟨y, hy⟩, hsub⟩ := h.occupied B hb
    apply conflict _ (hsub hy) (fun h => ho ⟨y, mem_inter.mpr ⟨h, hy⟩⟩)
    apply h.parallel _ (insert_subset (hsub hy) sub) (large.trans
      (card_le_card (subset_insert ..))) (fun j => mem_insert_of_mem (terminals j)) B hb y
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hx => ho ⟨x, mem_inter.mpr ⟨hx, h.2⟩⟩),
      fun he => ⟨Or.inl he, he.symm ▸ hy⟩⟩
  exact ⟨terminals, pairs, h.full _ sub large terminals pairs⟩

theorem greedy_seed {X J : Type*} [DecidableEq X] (U A : Finset X)
    (rank : Finset X → ℕ) (h : Exposure U rank J)
    (sub : A ⊆ U) (large : 3 ≤ A.card) (k : ℕ) (bound : rank U ≤ k) :
    A ⊆ greedy U rank A k ∧ greedy U rank A k ⊆ U ∧
    (greedy U rank A k).card ≤ A.card + k ∧ rank (greedy U rank A k) = rank U := by
  have invariant (m : ℕ) :
      A ⊆ greedy U rank A m ∧ greedy U rank A m ⊆ U ∧
      (greedy U rank A m).card ≤ A.card + m ∧
      min m (rank U) ≤ rank (greedy U rank A m) := by
    induction m with
    | zero => simp [greedy, sub]
    | succ m ih =>
      obtain ⟨hs, hu, hc, hr⟩ := ih
      let B := greedy U rank A m
      rw [greedy, advance]
      split
      · rename_i e
        obtain ⟨hy, hy'⟩ := e.choose_spec
        have hlast := h.bounded _ (insert_subset hy hu)
        have size := card_insert_le e.choose B
        dsimp [B] at size
        exact ⟨hs.trans (subset_insert ..), insert_subset hy hu, by omega, by omega⟩
      · rename_i e
        push Not at e
        have hfull := (rank_closure U B rank h hu (large.trans (card_le_card hs)) e).2.2
        exact ⟨hs, hu, by omega, hfull.symm ▸ min_le_right _ _⟩
  obtain ⟨hs, hu, hc, hr⟩ := invariant k
  rw [min_eq_right bound] at hr
  exact ⟨hs, hu, hc, le_antisymm (h.bounded _ hu) hr⟩
end BlobReconstructionProof
