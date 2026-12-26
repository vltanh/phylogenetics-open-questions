import SharedClusters.Diamonds
import SharedClusters.UniformLength

namespace SharedClusters

open Finset
open UniformLength

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

theorem minimal_move_legal {P Q : PartitionState H} (h : MinimalMove H P Q) :
    LegalMove H P Q := by
  rcases h with ⟨A, hA, heq⟩
  exact ⟨A, hA.1, heq⟩

theorem minimal_move_decreases {P Q : PartitionState H} (h : MinimalMove H P Q) :
    partitionRank Q < partitionRank P := by
  rcases h with ⟨A, hA, heq⟩
  change Q.1.card < P.1.card
  rw [heq]
  exact merge_decreases P.2 hA.1

theorem minimal_move_diamond : StrongDiamond (MinimalMove H) := by
  intro P Q R hQ hR
  rcases minimal_step_diamond P.2 hQ hR with heq | ⟨S, hQS, hRS⟩
  · exact Or.inl (Subtype.ext heq)
  · have hvalid : BlockPartition H S := by
      rcases hQS with ⟨A, hA, rfl⟩
      exact merge_partition Q.2 hA.1
    exact Or.inr ⟨⟨S, hvalid⟩, hQS, hRS⟩

/-- Every legal merge has a positive-length refinement to exactly the same
partition, using only inclusion-minimal legal merges. -/
theorem legal_move_refines {P Q : PartitionState H} (h : LegalMove H P Q) :
    ∃ k, 0 < k ∧ Steps (MinimalMove H) P Q k := by
  classical
  have aux : ∀ n, ∀ P Q : PartitionState H, ∀ A : Finset (Finset X),
      A.card = n → Legal H P.1 A → Q.1 = mergeBlocks P.1 A →
      ∃ k, 0 < k ∧ Steps (MinimalMove H) P Q k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P Q A hsize hA hQ
      obtain ⟨B, hB, hBA⟩ := minimal_exists_inside hA
      by_cases hBAeq : B = A
      · subst B
        exact ⟨1, by omega, Q, ⟨A, hB, hQ⟩, rfl⟩
      · let P' : PartitionState H := ⟨mergeBlocks P.1 B, merge_partition P.2 hB.1⟩
        let C := residualChoice B A
        have hout : (A \ B).Nonempty := by
          apply nonempty_sdiff_of_not_subset
          intro hAB
          exact hBAeq (subset_antisymm hBA hAB)
        have hdiffpos : 0 < (A \ B).card := card_pos.mpr hout
        have hcsize : C.card = (A \ B).card + 1 :=
          residual_card P.2 hB.1.1 hB.1.2.1 hA.1
        have hClt : C.card < n := by
          have hsplit := card_sdiff_add_card_eq_card hBA
          have hbcard := hB.1.2.1
          omega
        have hC : Legal H P'.1 C := by
          refine ⟨residual_subset hA.1, by omega, ?_⟩
          change Soft H (blockUnion (residualChoice B A))
          rw [residual_union P.2 hB.1.1 hA.1, union_eq_right.mpr hBA]
          exact hA.2.2
        have hEnd : Q.1 = mergeBlocks P'.1 C := by
          change Q.1 = mergeBlocks (mergeBlocks P.1 B) (residualChoice B A)
          rw [merge_residual P.2 hB.1.1 hB.1.2.1 hA.1, union_eq_right.mpr hBA]
          exact hQ
        obtain ⟨k, hk, hpath⟩ := ih C.card hClt P' Q C rfl hC hEnd
        exact ⟨k + 1, by omega, P', ⟨B, hB, rfl⟩, hpath⟩
  rcases h with ⟨A, hA, hQ⟩
  exact aux A.card P Q A rfl hA hQ

theorem minimal_run_exists (P : PartitionState H) :
    ∃ n, TerminalRun (MinimalMove H) P n :=
  terminal_run_exists (MinimalMove H) partitionRank
    (fun h => minimal_move_decreases h) P

theorem minimal_run_length_unique (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (MinimalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) :
    n = m :=
  terminal_length_unique (MinimalMove H) partitionRank
    (fun h => minimal_move_decreases h) minimal_move_diamond P hn hm

/-- Every complete inclusion-minimal contraction sequence is at least as long
as every complete unrestricted legal contraction sequence. -/
theorem minimal_run_is_longest (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n)
    (hm : TerminalRun (MinimalMove H) P m) : n ≤ m := by
  apply refined_run_bound (MinimalMove H) (LegalMove H) partitionRank
    (fun h => minimal_move_decreases h) minimal_move_diamond
    (fun h => legal_move_refines h) ?_ P hn hm
  intro Q hterminal R hQR
  exact hterminal R (minimal_move_legal hQR)

theorem minimum_cardinality_is_minimal {P A : Finset (Finset X)}
    (hA : Legal H P A) (hmin : ∀ B, Legal H P B → A.card ≤ B.card) :
    Minimal H P A := by
  refine ⟨hA, ?_⟩
  intro B hB hBA
  exact eq_of_subset_of_card_le hBA (hmin B hB)

theorem whole_choice_legal (P : PartitionState H) (hc : 2 ≤ P.1.card) : Legal H P.1 P.1 := by
  refine ⟨subset_rfl, hc, ?_⟩
  change Soft H (P.1.biUnion id)
  rw [P.2.2.2.1]
  intro C hC
  exact Or.inr (Or.inl (subset_univ C))

theorem terminal_iff_small (P : PartitionState H) :
    Terminal (MinimalMove H) P ↔ P.1.card ≤ 1 := by
  constructor
  · intro ht
    by_contra hn
    have hw := whole_choice_legal P (by omega)
    obtain ⟨A, hA, _⟩ := minimal_exists_inside hw
    let Q : PartitionState H := ⟨mergeBlocks P.1 A, merge_partition P.2 hA.1⟩
    exact ht Q ⟨A, hA, rfl⟩
  · intro hc Q hPQ
    rcases hPQ with ⟨A, hA, _⟩
    have ha := hA.1.2.1
    have hle := card_le_card hA.1.1
    omega

theorem singleton_soft (H : Finset (Finset X)) (x : X) : Soft H {x} := by
  intro C hC
  by_cases hx : x ∈ C
  · exact Or.inl (singleton_subset_iff.mpr hx)
  · right; right
    rw [disjoint_left]
    intro y hy hyC
    have heq := mem_singleton.mp hy
    exact hx (heq ▸ hyC)

/-- The actual initial current leaves are the singleton original taxa. -/
theorem initial_partition (H : Finset (Finset X)) :
    BlockPartition H (univ.image (fun x : X => ({x} : Finset X))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_image.mp hB with ⟨x, _, rfl⟩
    exact singleton_nonempty x
  · intro B hB C hC hBC
    rcases mem_image.mp hB with ⟨x, _, rfl⟩
    rcases mem_image.mp hC with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun heq => hBC (by rw [heq])
    simp [hxy]
  · ext x
    simp
  · intro B hB
    rcases mem_image.mp hB with ⟨x, _, rfl⟩
    exact singleton_soft H x

end SharedClusters
