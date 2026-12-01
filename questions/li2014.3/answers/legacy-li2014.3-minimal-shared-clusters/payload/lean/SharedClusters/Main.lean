import SharedClusters.Quotients

namespace SharedClusters

open Finset
open UniformLength

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem phyloTree_eq_of_clades {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T U : PhyloTree Y) (h : T.clades = U.clades) : T = U := by
  cases T
  cases U
  cases h
  rfl

theorem quotient_tree_exists (T : PhyloTree X) (hP : BlockPartition H P) :
    ∃ V : PhyloTree (CurrentLeaf P), V.clades = quotientClades T P :=
  ⟨quotientTree T hP, rfl⟩

/-- This version mentions only the independent, theorem-free quotient-clade
formula and ordinary well-formed input trees. -/
theorem literal_quotient_shared_iff (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    (A : Finset (CurrentLeaf P)) (hc : 2 ≤ A.card) :
    Shared V W A ↔ Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  have hv : V = quotientTree T hP := phyloTree_eq_of_clades V _ hV
  have hw : W = quotientTree U hP := phyloTree_eq_of_clades W _ hW
  subst V
  subst W
  exact quotient_shared_iff_legal T U hP A hc

theorem minimum_card_move_minimal {P Q : PartitionState H} (h : MinimumCardMove H P Q) :
    MinimalMove H P Q := by
  rcases h with ⟨A, hA, hmin, heq⟩
  exact ⟨A, minimum_cardinality_is_minimal hA hmin, heq⟩

/-- Nonnegative weighted optima also give minimal moves when equal-cost ties
are resolved by current-leaf cardinality. Arbitrary zero-cost ties do not. -/
theorem weighted_cardinality_tie_is_minimal {P A : Finset (Finset X)}
    (w : Finset X → ℕ) (hA : Legal H P A)
    (hweight : ∀ B, Legal H P B → weight w A ≤ weight w B)
    (htie : ∀ B, Legal H P B → weight w A = weight w B → A.card ≤ B.card) :
    Minimal H P A := by
  refine ⟨hA, ?_⟩
  intro B hB hBA
  have heq : weight w A = weight w B := le_antisymm (hweight B hB) (weight_mono w hBA)
  exact eq_of_subset_of_card_le hBA (htie B hB heq)

theorem minimum_card_move_exists (P : PartitionState H) (hc : 2 ≤ P.1.card) :
    ∃ Q, MinimumCardMove H P Q := by
  classical
  let F := P.1.powerset.filter (Legal H P.1)
  have hPmem : P.1 ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, whole_choice_legal P hc⟩
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image Finset.card ⟨P.1, hPmem⟩
  have hlegal := (mem_filter.mp hA).2
  let Q : PartitionState H := ⟨mergeBlocks P.1 A, merge_partition P.2 hlegal⟩
  refine ⟨Q, A, hlegal, ?_, rfl⟩
  intro B hB
  exact hmin B (mem_filter.mpr ⟨mem_powerset.mpr hB.1, hB⟩)

theorem minimum_card_terminal_small (P : PartitionState H)
    (ht : Terminal (MinimumCardMove H) P) : P.1.card ≤ 1 := by
  by_contra h
  obtain ⟨Q, hQ⟩ := minimum_card_move_exists P (by omega)
  exact ht Q hQ

theorem minimum_card_run_minimal (P : PartitionState H) {n : ℕ}
    (h : TerminalRun (MinimumCardMove H) P n) : TerminalRun (MinimalMove H) P n := by
  induction n generalizing P with
  | zero =>
    exact (terminal_iff_small P).mpr (minimum_card_terminal_small P h)
  | succ n ih =>
    rcases h with ⟨Q, hQ, htail⟩
    exact ⟨Q, minimum_card_move_minimal hQ, ih Q htail⟩

theorem minimum_card_run_exists (P : PartitionState H) :
    ∃ n, TerminalRun (MinimumCardMove H) P n :=
  terminal_run_exists (MinimumCardMove H) partitionRank
    (fun h => minimal_move_decreases (minimum_card_move_minimal h)) P

/-- The minimum-cardinality strategy is globally longest among all complete
legal contraction sequences, with current blocks counted as single leaves. -/
theorem minimum_card_run_is_longest (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n)
    (hm : TerminalRun (MinimumCardMove H) P m) : n ≤ m :=
  minimal_run_is_longest P hn (minimum_card_run_minimal P hm)

/-- The polynomial candidate search on the actual collapsed trees supplies a
minimum-cardinality block move. The exhaustive finite set used in the abstract
existence lemma is not needed by the implemented algorithm. -/
theorem quotient_minimum_supplies_move (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    {A : Finset (CurrentLeaf P)}
    (hA : MinimumShared (quotientTree T hP) (quotientTree U hP)
      (fun _ => 1) A) :
    Legal (T.clades ∪ U.clades) P (currentBlocks P A) ∧
      ∀ B, Legal (T.clades ∪ U.clades) P B → (currentBlocks P A).card ≤ B.card := by
  have hlegal := (quotient_shared_iff_legal T U hP A hA.2.1).mp hA.1
  refine ⟨hlegal, ?_⟩
  intro B hB
  have himage : currentBlocks P (asCurrent P B) = B := currentBlocks_asCurrent hB.1
  have hcard : (asCurrent P B).card = B.card := by
    rw [← currentBlocks_card, himage]
  have hbc : 2 ≤ (asCurrent P B).card := by simpa [hcard] using hB.2.1
  have hbshared : Shared (quotientTree T hP) (quotientTree U hP) (asCurrent P B) := by
    apply (quotient_shared_iff_legal T U hP (asCurrent P B) hbc).mpr
    simpa [himage] using hB
  have hmin := hA.2.2 (asCurrent P B) hbshared hbc
  simpa [hcard] using hmin

end SharedClusters
