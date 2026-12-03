module

public import CharacterCompression.Main

public section

namespace CharacterCompressionChallenge

open CharacterCompression

/-- Lemma 1, representative leaf paths suffice for convexity. -/
theorem star_criterion {n r : ℕ} (T : Tree n) (c : Character n r) :
    Convex T c ↔ ∀ q, StarQuartet c q → Displays T q :=
  CharacterCompression.star_criterion T c

/-- Lemma 1, the ordered quartet tuples use two of at most n representative paths. -/
theorem star_quartet_count {n r : ℕ} (c : Character n r) :
    Set.ncard {q | StarQuartet c q} ≤ n ^ 2 :=
  CharacterCompression.star_quartet_count c

/-- Lemma 2, quartet display is annihilation of every rooted edge vector. -/
theorem edge_evaluation {n : ℕ} (T : Tree n) (root : Fin n) (q : Quartet n) :
    Displays T q ↔ ∀ z ∈ EdgeVectors T root, QuartetEquation root q z = 0 :=
  CharacterCompression.edge_evaluation T root q

/-- Lemma 2, the edge vectors entering internal vertices form a basis. -/
theorem edge_rank {n : ℕ} (hn : 4 ≤ n) (T : Tree n) (root : Fin n) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (EdgeVectors T root)) = n - 2 :=
  CharacterCompression.edge_rank hn T root

/-- Theorem 3, compression preserves exactly all binary perfect phylogenies. -/
theorem retain_characters {n k r : ℕ} (hn : 4 ≤ n) (data : Fin k → Character n r) :
    ∃ cols : Finset (Fin k),
      cols.card ≤ Nat.choose (n - 2) 2 + 1 ∧
      ((∃ T : Tree n, PerfectFor T data Finset.univ) →
        cols.card ≤ Nat.choose (n - 2) 2) ∧
      ∀ T : Tree n, PerfectFor T data Finset.univ ↔ PerfectFor T data cols :=
  CharacterCompression.retain_characters hn data

/-- Theorem 4, upper bound on the bookkept stage counts of the composed algorithm. -/
theorem work_bound {n k r retained : ℕ} (hn : 4 ≤ n)
    (hr : retained ≤ Nat.choose (n - 2) 2 + 1) :
    WorkBound n k r retained ≤ 5 * (n ^ 2 * k + n ^ 6 + 4 ^ r * n ^ 5) :=
  CharacterCompression.work_bound hn hr

/-- Theorem 4, the same bound has the conjectured form in the long-alignment regime. -/
theorem long_alignment_bound {n k r retained : ℕ} (hn : 4 ≤ n) (hk : n ^ 4 ≤ k)
    (hr : retained ≤ Nat.choose (n - 2) 2 + 1) :
    WorkBound n k r retained ≤ 15 * (4 ^ r * n ^ 2 * k) :=
  CharacterCompression.long_alignment_bound hn hk hr

end CharacterCompressionChallenge
