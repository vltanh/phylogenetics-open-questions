import OptimalRemoval.Partition

namespace OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem search_eq_candidates (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card)
    (r : ℕ) (E P : Finset α) (hE : E ⊆ U) (hk : E.card + r = k) :
    search M U r E P = candidates M U k E P := by
  classical
  induction r generalizing E P with
  | zero =>
      exact (candidates_zero hE (by simpa using hk)).symm
  | succ r ih =>
      have hn : ¬ Feasible M U E := by
        intro h
        have := hmin E hE h
        omega
      let w := pickWitness M (U \ E) hn
      have ha := Finset.mem_sdiff.mp w.a_mem
      have hb := Finset.mem_sdiff.mp w.b_mem
      have hc := Finset.mem_sdiff.mp w.c_mem
      have hEa : insert w.a E ⊆ U := Finset.insert_subset_iff.mpr ⟨ha.1, hE⟩
      have hEb : insert w.b E ⊆ U := Finset.insert_subset_iff.mpr ⟨hb.1, hE⟩
      have hEc : insert w.c E ⊆ U := Finset.insert_subset_iff.mpr ⟨hc.1, hE⟩
      have hka : (insert w.a E).card + r = k := by
        rw [Finset.card_insert_of_not_mem ha.2]
        omega
      have hkb : (insert w.b E).card + r = k := by
        rw [Finset.card_insert_of_not_mem hb.2]
        omega
      have hkc : (insert w.c E).card + r = k := by
        rw [Finset.card_insert_of_not_mem hc.2]
        omega
      rw [search, dif_neg hn]
      change (search M U r (insert w.a E) P ∪
        search M U r (insert w.b E) (insert w.a P) ∪
        search M U r (insert w.c E) (insert w.b (insert w.a P))) = _
      rw [ih _ _ hEa hka, ih _ _ hEb hkb, ih _ _ hEc hkc]
      exact (candidates_partition w).symm

theorem search_card_le (M : Model α β) (U : Finset α)
    (r : ℕ) (E P : Finset α) : (search M U r E P).card ≤ 3 ^ r := by
  classical
  have ht (E P : Finset α) : (terminal M U E P).card ≤ 1 := by
    unfold terminal
    exact (Finset.card_filter_le _ _).trans (by simp)
  induction r generalizing E P with
  | zero => simpa [search] using ht E P
  | succ r ih =>
      by_cases h : Feasible M U E
      · rw [search, dif_pos h]
        have hp : 0 < 3 ^ (r + 1) := pow_pos (by decide) _
        exact (ht E P).trans (by omega)
      · rw [search, dif_neg h]
        let w := pickWitness M (U \ E) h
        let A := search M U r (insert w.a E) P
        let B := search M U r (insert w.b E) (insert w.a P)
        let C := search M U r (insert w.c E) (insert w.b (insert w.a P))
        change (A ∪ B ∪ C).card ≤ 3 ^ (r + 1)
        have hA : A.card ≤ 3 ^ r := ih _ _
        have hB : B.card ≤ 3 ^ r := ih _ _
        have hC : C.card ≤ 3 ^ r := ih _ _
        have hAB := Finset.card_union_le A B
        have hABC := Finset.card_union_le (A ∪ B) C
        rw [pow_succ]
        omega

theorem all_optimal_correct (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    search M U k ∅ ∅ = candidates M U k ∅ ∅ := by
  apply search_eq_candidates M U k hmin
  · exact Finset.empty_subset _
  · simp

theorem all_optimal_count_le (M : Model α β) (U : Finset α) (k : ℕ)
    (hmin : ∀ D ⊆ U, Feasible M U D → k ≤ D.card) :
    (candidates M U k ∅ ∅).card ≤ 3 ^ k := by
  rw [← all_optimal_correct M U k hmin]
  exact search_card_le M U k ∅ ∅

end OptimalRemoval
