module

public import GallCoverage.Capacity

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {X : Type*} [DecidableEq X]

lemma list_union_bound {I : Type*} [DecidableEq I] (items : List I)
    (f : I → Finset X) :
    (items.toFinset.biUnion f).card ≤ (items.map (fun x => (f x).card)).sum := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,biUnion_insert]
    exact (card_union_le ..).trans (Nat.add_le_add_left ih _)

lemma list_sum_bound {I : Type*} (items : List I) (f : I → ℕ) (bound : ℕ)
    (small : ∀ i ∈ items, f i ≤ bound) :
    (items.map f).sum ≤ items.length * bound := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have h := small x (by simp)
    have h' := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- `thm:lower` -/
theorem schedule_lower {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (capacity : 0 < s) (hd : 0 < d)
    (runs : List (List (Finset X))) (parts : ∀ run ∈ runs, partitionsTaxa taxa s run)
    (cover : ∀ T ⊆ taxa, T.card = d → ∃ Y ∈ runs.flatten.toFinset, T ⊆ Y) :
    taxa.card.choose d ≤ runs.length *
      (taxa.card / s * s.choose d + (taxa.card % s).choose d) := by
  let f (gs : List (Finset X)) := gs.toFinset.biUnion (powersetCard d)
  have full : powersetCard d taxa ⊆ runs.toFinset.biUnion f := by
    intro T hT
    obtain ⟨sT,cT⟩ := mem_powersetCard.mp hT
    obtain ⟨Y,hY,sub⟩ := cover T sT cT
    obtain ⟨run,hr,hg⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hY)
    exact mem_biUnion.mpr ⟨run,List.mem_toFinset.mpr hr,mem_biUnion.mpr
      ⟨Y,List.mem_toFinset.mpr hg,mem_powersetCard.mpr ⟨sub,cT⟩⟩⟩
  rw [←card_powersetCard]
  refine ((card_le_card full).trans (list_union_bound runs f)).trans
    (list_sum_bound _ _ _ ?_)
  intro run hr
  refine (list_union_bound run (powersetCard d)).trans ?_
  simp only [card_powersetCard]
  exact partition_bound taxa s d capacity hd run (parts _ hr)

end GallCoverageProof
