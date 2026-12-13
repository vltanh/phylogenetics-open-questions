import HaplotypeRank.Challenge

namespace HaplotypeRankSolution

open HaplotypeRank

variable {ι : Type} [Fintype ι]

theorem rank_comparison (G : Finset (Genotype ι)) (E : Explanation G) :
    rank G + E.components ≤ E.size ∧
      (Compatible E.haplotypes → rank G + E.components = E.size) := by
  sorry

theorem approximation_bound (G : Finset (Genotype ι)) (nonempty : G.Nonempty)
    (E : Explanation G) (compatible : Compatible E.haplotypes) (P : Explanation G) :
    ((forced G).card = 0 → E.size ≤ 2 * rank G ∧ 2 * rank G + 2 ≤ 2 * P.size) ∧
    (0 < (forced G).card →
      E.size + (forced G).card ≤ 2 * rank G + 2 ∧ 2 * rank G + 2 ≤ 2 * P.size) := by
  sorry

theorem compression_preserves_budgets (G : Finset (Genotype ι)) :
    (∃ C, ColumnReps G C) ∧
    ∀ (C : Finset ι), ColumnReps G C → ∀ (s : ℕ),
      (PH G s ↔ PH (reduce G C) s) ∧ (MPPH G s ↔ MPPH (reduce G C) s) := by
  sorry

theorem compressed_size_bound (G : Finset (Genotype ι)) (C : Finset ι)
    (reps : ColumnReps G C) (feasible : ∃ E : Explanation G, Compatible E.haplotypes) :
    (PH G 0 ↔ G = ∅) ∧
    (PH G 1 ↔ G.card ≤ 1 ∧ ∀ g ∈ G, ∀ i, g i ≠ 2) ∧
    (∀ s : ℕ, 2 ≤ s → PH G s →
      (reduce G C).card ≤ s * (s + 1) / 2 ∧ C.card ≤ 4 * s - 5) := by
  sorry

theorem phase_lifting (G : Finset (Genotype ι)) (B : Finset G) (C : Finset ι)
    (basis : MaskBasis G B) (spans : SpansFeatures G B C)
    (V : Type) (phase : G → V × V)
    (kept : ∀ j ∈ C, ∃ value, RealizesColumn phase j value) :
    ∀ j, ∃ value, RealizesColumn phase j value := by
  sorry

theorem unrestricted_kernel (G : Finset (Genotype ι)) (s : ℕ) (hs : 2 ≤ s) :
    (PH G s → G.card ≤ s * (s + 1) / 2 ∧ maskRank G ≤ s - 1) ∧
    ((G.card ≤ s * (s + 1) / 2 ∧ maskRank G ≤ s - 1) →
      ∃ (B : Finset G) (C : Finset ι), MaskBasis G B ∧ SpansFeatures G B C ∧
        LinearIndependent (ZMod 2) (fun j : C => feature G B j.val) ∧
        (reduce G C).card ≤ s * (s + 1) / 2 ∧ C.card ≤ columnBudget s ∧
        (∀ t : ℕ, PH G t ↔ PH (reduce G C) t) ∧
        (∀ k l : ℕ, Bounded G k l → Bounded (reduce G C) k l)) := by
  sorry

theorem cycle_bounded (n : ℕ) (hn : 3 ≤ n) :
    Bounded (cycle n) 3 2 := by
  sorry

theorem cycle_optima (n : ℕ) (hn : 3 ≤ n) (s : ℕ) :
    (PH (cycle n) s ↔ n + 1 ≤ s) ∧ (MPPH (cycle n) s ↔ (3 * n + 1) / 2 ≤ s) := by
  sorry

end HaplotypeRankSolution
