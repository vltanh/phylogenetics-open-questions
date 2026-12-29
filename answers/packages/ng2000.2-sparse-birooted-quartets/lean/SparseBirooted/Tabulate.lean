module

public import SparseBirooted.Boundary
public import SparseBirooted.TableDefs

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

/-- `thm:table` A table layer stores precisely the feasible subsets up to its size limit. -/
theorem table_entry (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid)
    (U S : Finset α) (k : Nat) :
    S ∈ table Q U k ↔ S ⊆ U ∧ S.card ≤ k ∧ Feasible Q S := by
  induction k generalizing S with
  | zero =>
    simp only [table, Finset.notMem_empty, false_iff, not_and]
    intro _ hs h
    rw [split_recurrence Q hv] at h
    rcases h with h|⟨A,ha,hl,_⟩
    · omega
    · have := Finset.card_le_card (Finset.mem_powerset.mp ha)
      omega
  | succ k ih =>
    simp only [table,Finset.mem_union,ih,Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro (⟨hu,hs,hf⟩|⟨⟨hu,hs⟩,h⟩)
      · exact ⟨hu,by omega,hf⟩
      refine ⟨hu,hs.le,(split_recurrence Q hv S).mpr ?_⟩
      rcases h with h|⟨A,ha,hl,hr,hc,⟨_,_,h1⟩,⟨_,_,h2⟩⟩
      · exact .inl h
      · exact .inr ⟨A,ha,hl,hr,hc,h1,h2⟩
    · rintro ⟨hu,hs,hf⟩
      by_cases he : S.card ≤ k
      · exact .inl ⟨hu,he,hf⟩
      refine .inr ⟨⟨hu,by omega⟩,?_⟩
      rcases (split_recurrence Q hv S).mp hf with h|⟨A,ha,hl,hr,hc,h1,h2⟩
      · exact .inl h
      have ht := Finset.mem_powerset.mp ha
      have heq := Finset.card_sdiff_of_subset ht
      exact .inr ⟨A,ha,hl,hr,hc,⟨ht.trans hu,by omega,h1⟩,
        ⟨Finset.sdiff_subset.trans hu,by omega,h2⟩⟩

/-- `thm:table` The final membership test decides the input problem. -/
theorem table_correct (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : decideTable L Q x y = true ↔ Consistent L Q := by
  have hv : ∀ q ∈ core Q x y, q.Valid := fun q h => g.valid q (List.mem_filter.mp h).1
  unfold decideTable
  dsimp only
  rw [decide_eq_true_eq,table_entry _ hv,full_display _ _ (core_listed L Q x y g),
    kernel_iff L Q x y g]
  simp

/-- `thm:table` Excess limits table occupancy and the number of candidate splits. -/
theorem table_bounds (L : List α) (Q : List (Quartet α)) (x y : α) (g : Active L Q x y)
    (k : Nat) :
    let S := (coreTaxa L Q x y).toFinset
    (table (core Q x y) S k).card ≤ 2 ^ (excess L Q x y + 2) ∧
    splitCount S ≤ 3 ^ (excess L Q x y + 2) := by
  intro S
  have hv : ∀ q ∈ core Q x y, q.Valid := fun q h => g.valid q (List.mem_filter.mp h).1
  have ht : S.card ≤ excess L Q x y + 2 := by
    dsimp only [S]
    rw [coreTaxa,List.toFinset_card_of_nodup (g.nodup.filter _)]
    exact kernel_taxa_bound L Q x y g
  have hs : table (core Q x y) S k ⊆ S.powerset := fun _ hm =>
    Finset.mem_powerset.mpr ((table_entry _ hv ..).mp hm).1
  rw [split_count]
  refine ⟨(Finset.card_le_card hs).trans ?_,Nat.pow_le_pow_right (by decide) ht⟩
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) ht

end SparseBirooted
