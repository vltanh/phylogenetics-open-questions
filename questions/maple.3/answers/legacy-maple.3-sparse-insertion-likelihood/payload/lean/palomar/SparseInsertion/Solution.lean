import SparseInsertion.Main

namespace SparseInsertionChallenge
open SparseInsertion
variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- Theorem 1; source-reviewed, uncompiled draft. -/
theorem compile_correct (t : Tree R d) : t.compile.eval = t.eval := by
  exact SparseInsertion.compile_correct t

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem compile_tips (t : Tree R d) : t.compile.tips = t.support := by
  exact SparseInsertion.compile_tips t

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem compile_nodes (t : Tree R d) (h : 0 < t.support) :
    t.compile.nodes + 1 = 2 * t.support := by
  exact SparseInsertion.compile_nodes t h

/-- Theorem 2; source-reviewed, uncompiled draft. -/
theorem compile_empty_nodes (t : Tree R d) (h : t.support = 0) :
    t.compile.nodes = 0 := by
  exact SparseInsertion.compile_empty_nodes t h

/-- Theorem 3(a); source-reviewed, uncompiled draft. -/
theorem pathTransfer_correct (ms : List (Transfer R d)) (x : Vec R d) :
    pathTransfer ms x = pathApply ms x := by
  exact SparseInsertion.pathTransfer_correct ms x

/-- Theorem 3(b); source-reviewed, uncompiled draft. -/
theorem pathTransfer_append (xs ys : List (Transfer R d)) :
    pathTransfer (xs ++ ys) = (pathTransfer xs).comp (pathTransfer ys) := by
  exact SparseInsertion.pathTransfer_append xs ys

/-- Theorem 3(c); source-reviewed, uncompiled draft. -/
theorem pushSource_correct (birth ancestor : Source R d) (m : Transfer R d)
    (x : Vec R d) :
    pushSource birth ancestor m x = birth x + ancestor (m x) := by
  exact SparseInsertion.pushSource_correct birth ancestor m x

/-- Theorem 3(d); source-reviewed, uncompiled draft. -/
theorem sourcePath_correct (steps : List (Source R d × Transfer R d))
    (a : Source R d) (x : Vec R d) :
    sourcePath a steps x =
      a (pathApply (steps.map Prod.snd) x) + pathBirths steps x := by
  exact SparseInsertion.sourcePath_correct steps a x

/-- Theorem 3(e); source-reviewed, uncompiled draft. -/
theorem pathTransfer_chunks (chunks : List (List (Transfer R d))) :
    pathTransfer (chunks.map pathTransfer) = pathTransfer chunks.flatten := by
  exact SparseInsertion.pathTransfer_chunks chunks

/-- Theorem 3(f); source-reviewed, uncompiled draft. -/
theorem selectedChunks_bound (candidates : List (Bool × List (Transfer R d))) :
    (selectedChunks candidates).length ≤ candidates.length := by
  exact SparseInsertion.selectedChunks_bound candidates

/-- Proposition 4; source-reviewed, uncompiled draft. -/
theorem virtual_query_budget (s : Skeleton R d) (L : ℕ) :
    (s.nodes - 1) * (L + 1) + s.nodes =
      (2 * s.tips - 2) * (L + 1) + (2 * s.tips - 1) := by
  exact SparseInsertion.virtual_query_budget s L

end SparseInsertionChallenge
