import MotifBundles.Defs

set_option autoImplicit false

namespace MotifBundlesChallenge

open MotifBundles

theorem merge_equivalence (n m : ℕ) (M : Finset ColumnPair) (hgrid : InGrid n m M) :
    Matching M ↔ ∃ L R : ℕ → ℕ, StrictMono L ∧ StrictMono R ∧
      ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ m → ((i, j) ∈ M ↔ L i = R j) := by
  sorry

theorem chain_score_bound (B : List DiagonalMotif) (C : List Run)
    (hB : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight)
    (hC : C.Pairwise BeforeRun) (positive : ∀ r ∈ C, 0 < r.length) :
    Matching (ChainPairs C) ∧ RunChainScore B C ≤ Score (Local B) (ChainPairs C) := by
  sorry

theorem trimmed_chain (B : List DiagonalMotif) (M : Finset ColumnPair)
    (positive : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight) (hM : Matching M) :
    ∃ C : List Run, C.Pairwise BeforeRun ∧
      (∀ r ∈ C, 0 < r.length ∧ r.first ∈ Starts B ∧ r.last ∈ Ends B) ∧
      ChainPairs C ⊆ M ∧ RunChainScore B C = Score (Local B) M := by
  sorry

theorem sparse_recurrence (B : List DiagonalMotif) (n m : ℕ)
    (positive : ∀ b ∈ B, 0 < b.run.length ∧ 0 ≤ b.weight ∧ InGrid n m b.run.pairs)
    (E : ColumnPair → ℚ) (hE : Recurrence B E) (v : ℚ)
    (top : Best {w | w = 0 ∨ ∃ t ∈ Ends B, w = E t} v) :
    Best (Values (Local B) n m) v := by
  sorry

theorem cut_forward (G : List ColumnPair) (n : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) (side : ℕ → Bool) :
    Matching (CutMatching n side) ∧ InGrid n (3 * n) (CutMatching n side) ∧
      Score (CutLibrary G) (CutMatching n side) = (CutValue G side : ℚ) := by
  sorry

theorem cut_backward (G : List ColumnPair) (n : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) (M : Finset ColumnPair)
    (hM : Matching M) (hgrid : InGrid n (3 * n) M) :
    ∃ side : ℕ → Bool, Score (CutLibrary G) M ≤ (CutValue G side : ℚ) := by
  sorry

theorem cut_threshold (G : List ColumnPair) (n k : ℕ)
    (valid : ∀ e ∈ G, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n) :
    (∃ M, Matching M ∧ InGrid n (3 * n) M ∧ (k : ℚ) ≤ Score (CutLibrary G) M) ↔
      ∃ side : ℕ → Bool, k ≤ CutValue G side := by
  sorry

theorem split_upper_bound (B : List LocalMotif) (split : LocalMotif → List LocalMotif)
    (h : ∀ b ∈ B, HasPieces b (split b)) (M : Finset ColumnPair) :
    Score B M ≤ Score (B.flatMap split) M := by
  sorry

end MotifBundlesChallenge
