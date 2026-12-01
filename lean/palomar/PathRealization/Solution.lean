module
public import PathRealization.Results
public section

namespace PathRealizationChallenge
open PathRealization

theorem partition_iff {n : ℕ} (hn : 2 ≤ n) (D : Demand n) :
    Realizable D ↔ Admissible D :=
  PathRealization.partition_iff hn D

theorem bounded_realization {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) :
    ∃ m, m ≤ n + 6 * positions D ∧ ∃ H : LabeledGraph n m, Network H ∧ Fits D H :=
  PathRealization.bounded_realization hn D hD

theorem row_necessary {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hD : Realizable D) (x : Fin n) :
    rowMass (fun i j => D.dist i j - 1) x ≤ 1 :=
  PathRealization.row_necessary hn D hD x

theorem code_sufficient {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (a : Fin n → Fin n → ℕ)
    (ha : ∀ i j, i ≠ j → 0 < a i j) (hm : ∀ i, rowMass a i ≤ 1)
    (hb : ∀ i j, i ≠ j → a i j + a j i + 1 ≤ D.dist i j) : Realizable D :=
  PathRealization.code_sufficient hn D a ha hm hb

theorem large_distances {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (h : ℕ)
    (slots : n - 1 ≤ 2 ^ h) (budget : ∀ i j, i ≠ j → 2 * h + 1 ≤ D.dist i j) :
    Realizable D :=
  PathRealization.large_distances hn D h slots budget

theorem constant_lower {n : ℕ} (hn : 3 ≤ n) (D : Demand n) (hD : Realizable D) (d : ℕ)
    (constant : ∀ i j, i ≠ j → D.dist i j = d) : n - 1 ≤ 2 ^ (d - 1) :=
  PathRealization.constant_lower hn D hD d constant

theorem three_taxa (D : Demand 3)
    (hab : D.dist 0 1 ≤ D.dist 0 2) (hbc : D.dist 0 2 ≤ D.dist 1 2) :
    Realizable D ↔ 3 ≤ D.dist 0 1 ∨
      (D.dist 0 1 = 2 ∧ ((D.dist 0 2 = 2 ∧ D.dist 1 2 = 2) ∨
        (D.dist 0 2 = 3 ∧ D.dist 1 2 = 3) ∨ 4 ≤ D.dist 0 2)) :=
  PathRealization.three_taxa D hab hbc

end PathRealizationChallenge
