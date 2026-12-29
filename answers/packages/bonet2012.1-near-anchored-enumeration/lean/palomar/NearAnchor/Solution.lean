module

public import NearAnchor.Main

@[expose] public section

namespace NearAnchorChallenge
open NearAnchor
attribute [local instance] Classical.propDecidable

/-- Lemma 1, paired-cluster equivalence. -/
theorem pairCut_iff_two_triples (H : Finset (Finset ℕ)) (lam : Laminar H)
    (a b c d : ℕ) :
    PairCut H a b c d ↔ Trip H ⟨a,b,c⟩ ∧ Trip H ⟨a,b,d⟩ := by
  exact NearAnchor.pairCut_iff_two_triples H lam a b c d

/-- Lemma 1, exceptional quartet. -/
theorem quartet_iff_two_branches (t : Tree) (ht : t.Legal) (q : Quartet) :
    t.displaysQuartet q ↔
      (t.displaysTriple ⟨q.a,q.b,q.c⟩ ∧ t.displaysTriple ⟨q.a,q.b,q.d⟩) ∨
      (t.displaysTriple ⟨q.c,q.d,q.a⟩ ∧ t.displaysTriple ⟨q.c,q.d,q.b⟩) := by
  exact NearAnchor.quartet_iff_two_branches t ht q

/-- Lemma 1, anchor conversion. -/
theorem anchor_reduction (t : Tree) (anchor a b c : ℕ)
    (fresh : anchor ∉ t.leaves) (ha : a ∈ t.leaves) (hc : c ∈ t.leaves) :
    (Tree.fork (.leaf anchor) t).displaysQuartet ⟨a,b,c,anchor⟩ ↔
      t.displaysTriple ⟨a,b,c⟩ := by
  exact NearAnchor.anchor_reduction t anchor a b c fresh ha hc

/-- Theorem 2, feasibility equivalence. -/
theorem feasible_iff_branch {k : ℕ} (X : Finset ℕ) (R : Finset Triple)
    (E : Fin k → Quartet) :
    MixedFeasible X R E ↔ ∃ choice : Fin k → Bool, RootFeasible X (Branch R E choice) := by
  exact NearAnchor.feasible_iff_branch X R E

/-- Theorem 2, proper-triple oracle composition. -/
theorem branch_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (correct : CorrectRootOracle oracle X)
    (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X) :
    branchOracle oracle R E = true ↔ MixedFeasible X R E := by
  exact NearAnchor.branch_oracle_correct oracle X correct R E hr hq

/-- Theorem 2, branch count. -/
theorem branch_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by
  exact NearAnchor.branch_count k

/-- Theorem 2, branch size. -/
theorem branch_size {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (choice : Fin k → Bool) : (Branch R E choice).card ≤ R.card + 2*k := by
  exact NearAnchor.branch_size R E choice

/-- Lemma 3, number of insertion sites. -/
theorem insertion_count (t : Tree) (x : ℕ) :
    (t.insertions x).length = 2*t.leafCount-1 := by
  exact NearAnchor.Tree.insertion_count t x

/-- Lemma 3, literal deletion inverse. -/
theorem prune_inserted (t : Tree) (x : ℕ) (hx : x ∉ t.leaves)
    {u : Tree} (hu : u ∈ t.insertions x) : u.prune x = some t := by
  exact NearAnchor.Tree.prune_inserted t x hx hu

/-- Lemma 3, distinct insertions. -/
theorem insertions_nodup (t : Tree) (x : ℕ) (hx : x ∉ t.leaves) :
    (t.insertions x).Nodup := by
  exact NearAnchor.Tree.insertions_nodup t x hx

/-- Lemma 3, disjoint parent families. -/
theorem insertion_parent_unique (s t : Tree) (x : ℕ)
    (hs : x ∉ s.leaves) (ht : x ∉ t.leaves) {u : Tree}
    (hu : u ∈ s.insertions x) (hv : u ∈ t.insertions x) : s = t := by
  exact NearAnchor.Tree.insertion_parent_unique s t x hs ht hu hv

/-- Lemma 3, canonical representation. -/
theorem inserted_canonical (t : Tree) (ht : t.Canonical) (x : ℕ)
    (hx : ∀ a ∈ t.leaves, a < x) {u : Tree} (hu : u ∈ t.insertions x) : u.Canonical := by
  exact NearAnchor.Tree.inserted_canonical t ht x hx hu

/-- Theorem 4, unique insertion histories. -/
theorem extensions_nodup (xs : List ℕ) (nodup : xs.Nodup) (t : Tree)
    (fresh : ∀ x ∈ xs, x ∉ t.leaves) : (extensions xs t).Nodup := by
  exact NearAnchor.extensions_nodup xs nodup t fresh

/-- Theorem 4, actual completion query. -/
theorem prefix_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    prefixOracle oracle R E xs t = true ↔
      ∃ u ∈ extensions xs t, u.on X ∧ Satisfies R E u := by
  exact NearAnchor.prefix_oracle_correct oracle X buildCorrect prefixProperty R E hr hq xs t h

/-- Theorem 4, exact filtered enumeration. -/
theorem enumerate_exact {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    enumerate (prefixOracle oracle R E) xs t =
      (extensions xs t).filter (fun u => decide (Satisfies R E u)) := by
  exact NearAnchor.enumerate_exact oracle X buildCorrect prefixProperty R E hr hq xs t h

/-- Theorem 4, every actual tree exactly once. -/
theorem all_solutions {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (a : ℕ) (h : Admissible X xs (.leaf a)) :
    (enumerate (prefixOracle oracle R E) xs (.leaf a)).Nodup ∧
    ∀ u, u ∈ enumerate (prefixOracle oracle R E) xs (.leaf a) ↔
      u.on X ∧ Satisfies R E u := by
  exact NearAnchor.all_solutions oracle X buildCorrect prefixProperty R E hr hq xs a h

/-- Corollary 5, uniqueness. -/
theorem two_output_classification (L : List Tree) :
    (L.take 2).length = min 2 L.length ∧
    ((L.take 2).length = 0 ↔ L = []) ∧
    ((L.take 2).length = 1 ↔ L.length = 1) ∧
    ((L.take 2).length = 2 ↔ 2 ≤ L.length) := by
  exact NearAnchor.two_output_classification L

/-- Corollary 5, supplied solutions. -/
theorem another_solution_prefix (L : List Tree) (hn : L.Nodup) (B : Finset Tree) :
    (∃ t ∈ L, t ∉ B) ↔ ∃ t ∈ L.take (B.card+1), t ∉ B := by
  exact NearAnchor.another_solution_prefix L hn B

/-- Section 4, scalar delay accounting only. -/
theorem delay_arithmetic (n k B overhead : ℕ) (nodeCalls : ℕ)
    (hcalls : nodeCalls ≤ 4*n*n) (hlocal : overhead ≤ 2^k*B) :
    nodeCalls*(2^k*B+overhead) ≤ 8*n*n*2^k*B := by
  exact NearAnchor.delay_arithmetic n k B overhead nodeCalls hcalls hlocal

end NearAnchorChallenge
