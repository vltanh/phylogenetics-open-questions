import ClonalMDMT.Main

namespace ClonalMDMTChallenge
open ClonalMDMT

/-- Lemma 2.1: leaf normalization. -/
theorem normalize {S : Species α} {G : Gene α} {p : Path}
    (M : WeakPlacement S G p) :
    ∃ q, ∃ N : Placement S G q, Prefix p q ∧ N.cost ≤ M.cost := by
  exact ClonalMDMT.normalize M

/-- Lemma 2.2(a): binary path capacity. -/
theorem leaf_path_bound {S : Species α} {p : Path} {a : α} (h : LeafAt S p a) :
    p.length + 1 ≤ S.leaves.length := by
  exact ClonalMDMT.leaf_path_bound h

/-- Lemma 2.2(b): extraction from every placement. -/
theorem spine_plan {S : Species α} (hu : S.unique) {a : α} {A : Path}
    (ha : LeafAt S A a) (bs : List α) (T : Shape) {p : Path}
    (M : Placement S (pad bs (clone a T)) p) :
    ∃ k ≤ bs.length, ∃ P : Plan T,
      p.length + (bs.length - k) + P.height ≤ A.length ∧ M.cost = k + P.cost := by
  exact ClonalMDMT.spine_plan hu ha bs T M

/-- Lemma 3.1: recurrence lower bound. -/
theorem dp_lower {T : Shape} (P : Plan T) {k : ℕ} (hh : P.height ≤ k) :
    dp T k ≤ P.cost := by
  exact ClonalMDMT.dp_lower P hh

/-- Lemma 3.1: recurrence attainment. -/
theorem dp_attained (T : Shape) (k : ℕ) :
    ∃ P : Plan T, P.height ≤ k ∧ P.cost = dp T k := by
  exact ClonalMDMT.dp_attained T k

/-- Proposition 3.3: table size. -/
theorem table_cells (T : Shape) (p : ℕ) :
    tableCells T p = (p + 1) * T.nodeCount := by
  exact ClonalMDMT.table_cells T p

/-- Theorem 3.2: canonical attainment. -/
theorem canonical_attains {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) :
    ∃ r, ∃ M : Placement (caterpillar bs a) (pad bs (clone a T)) r,
      M.cost = optimum T bs.length := by
  exact ClonalMDMT.canonical_attains hn T

/-- Theorem 3.2: optimization over all species trees. -/
theorem mdmt_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (Achievable a bs T) (optimum T bs.length) := by
  exact ClonalMDMT.mdmt_exact hn T

/-- Corollary 3.4: arbitrary positive-weight shapes. -/
theorem height_saturation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) (hp : T.positive) (hh : T.height ≤ bs.length) :
    IsLeast (Achievable a bs T) T.height := by
  exact ClonalMDMT.height_saturation hn T hp hh

/-- Theorem 4.1: clonal recurrence closed form. -/
theorem dp_perfect (h k : ℕ) : dp (perfect h) k = 2 ^ (h - k) - 1 := by
  exact ClonalMDMT.dp_perfect h k

/-- Theorem 4.1: two-parameter optimum. -/
theorem optimum_perfect (h p : ℕ) :
    optimum (perfect h) p = min p h + (2 ^ (h - p) - 1) := by
  exact ClonalMDMT.optimum_perfect h p

/-- Theorem 4.2: exact LCA optimum. -/
theorem lca_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (LCAAchievable a bs T) T.totalWeight := by
  exact ClonalMDMT.lca_exact hn T

/-- Corollary 4.3: perfect LCA value. -/
theorem perfect_lca {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (h : ℕ) :
    IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  exact ClonalMDMT.perfect_lca hn h

/-- Corollary 4.3: separation at p=h. -/
theorem exponential_separation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (h : ℕ) (hlen : bs.length = h) :
    IsLeast (Achievable a bs (perfect h)) h ∧
      IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  exact ClonalMDMT.exponential_separation hn h hlen

end ClonalMDMTChallenge
