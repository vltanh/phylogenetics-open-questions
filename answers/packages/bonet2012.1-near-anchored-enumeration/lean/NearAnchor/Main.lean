module

public import NearAnchor.Enumeration

@[expose] public section
namespace NearAnchor
open Finset
attribute [local instance] Classical.propDecidable

theorem treeTriples_proper (t : Tree) (X : Finset ℕ) (sub : t.leaves ⊆ X) :
    ∀ r ∈ treeTriples t, r.Proper X := by
  classical
  intro r hr
  have hp := (mem_filter.mp hr).2.1
  exact ⟨sub hp.1,sub hp.2.1,sub hp.2.2.1,hp.2.2.2⟩

theorem leaf_triples_empty (a : ℕ) : treeTriples (.leaf a) = ∅ := by
  classical
  simp [treeTriples,Tree.leaves,Triple.Proper]

theorem admissible_step (X : Finset ℕ) (x : ℕ) (xs : List ℕ) (t : Tree)
    (h : Admissible X (x :: xs) t) {u : Tree} (hu : u ∈ t.insertions x) :
    Admissible X xs u := by
  obtain ⟨legal,canon,nodup,sorted,large,cover⟩ := h
  have hn := List.nodup_cons.mp nodup
  have hs := List.pairwise_cons.mp sorted
  have hlarge := large x (List.mem_cons_self ..)
  have fresh : x ∉ t.leaves := fun hx => (lt_irrefl x) (hlarge x hx)
  refine ⟨Tree.inserted_legal t legal x fresh hu,
    Tree.inserted_canonical t canon x hlarge hu,hn.2,hs.2,?_,?_⟩
  · intro y hy a ha
    rw [Tree.inserted_leaves t x hu] at ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hs.1 y hy
    · exact large y (List.mem_cons_of_mem x hy) a ha
  · rw [cover,Tree.inserted_leaves t x hu,List.toFinset_cons]
    ext y
    simp [or_assoc,or_left_comm,or_comm]

theorem admissible_empty (X : Finset ℕ) (t : Tree) (h : Admissible X [] t) : t.on X := by
  obtain ⟨hl,hc,_,_,_,cover⟩ := h
  exact ⟨hl,hc,by simpa using cover.symm⟩

theorem extensions_on (X : Finset ℕ) (xs : List ℕ) (t : Tree)
    (h : Admissible X xs t) {u : Tree} (hu : u ∈ extensions xs t) : u.on X := by
  induction xs generalizing t with
  | nil =>
    simp only [extensions,List.mem_singleton] at hu
    subst u
    exact admissible_empty X t h
  | cons x xs ih =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    exact ih v (admissible_step X x xs t h hv) hu

/-- The actual query made by the implementation is a completion oracle.
The only two imported mathematical contracts are published rooted-triple
compatibility and the standard binary-prefix identification property. -/
theorem prefix_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    prefixOracle oracle R E xs t = true ↔
      ∃ u ∈ extensions xs t, u.on X ∧ Satisfies R E u := by
  classical
  have sub : t.leaves ⊆ X := by
    rw [h.2.2.2.2.2]
    exact subset_union_left
  have hp := treeTriples_proper t X sub
  have hc := branch_oracle_correct oracle X buildCorrect (R ∪ treeTriples t) E
    (fun r mem => (mem_union.mp mem).elim (hr r) (hp r)) hq
  change branchOracle oracle (R ∪ treeTriples t) E = true ↔ _
  rw [hc]
  constructor
  · rintro ⟨u,hu,hall,hE⟩
    have triples : ∀ r ∈ treeTriples t, u.displaysTriple r :=
      fun r mem => hall r (mem_union_right _ mem)
    exact ⟨u,(prefixProperty X xs t h u hu).mp triples,hu,
      ⟨fun r mem => hall r (mem_union_left _ mem),hE⟩⟩
  · rintro ⟨u,hext,hu,hR,hE⟩
    have triples := (prefixProperty X xs t h u hu).mpr hext
    refine ⟨u,hu,?_,hE⟩
    intro r mem
    exact (mem_union.mp mem).elim (hR r) (triples r)

/-- An end-to-end finite correctness theorem for the actual branch/prune
composition. In particular, no completion-oracle assumption is used here. -/
theorem enumerate_exact {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    enumerate (prefixOracle oracle R E) xs t =
      (extensions xs t).filter (fun u => decide (Satisfies R E u)) := by
  classical
  induction xs generalizing t with
  | nil =>
    have hc := prefix_oracle_correct oracle X buildCorrect prefixProperty R E hr hq [] t h
    have hon := admissible_empty X t h
    simp only [extensions,List.mem_singleton,exists_eq_left] at hc
    have heq : prefixOracle oracle R E [] t = true ↔ Satisfies R E t := by
      simpa [hon] using hc
    by_cases hs : Satisfies R E t
    · have ho := heq.mpr hs
      simp [enumerate,extensions,ho,hs]
    · have ho : prefixOracle oracle R E [] t = false :=
        Bool.eq_false_iff.mpr (fun ht => hs (heq.mp ht))
      simp [enumerate,extensions,ho,hs]
  | cons x xs ih =>
    have hc := prefix_oracle_correct oracle X buildCorrect prefixProperty R E hr hq (x::xs) t h
    by_cases ho : prefixOracle oracle R E (x::xs) t = true
    · simp only [enumerate,ho,↓reduceIte,extensions,List.filter_flatMap]
      apply List.flatMap_congr
      intro u hu
      exact ih u (admissible_step X x xs t h hu)
    · have empty : ((extensions (x::xs) t).filter
          (fun u => decide (Satisfies R E u))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        have hs : ¬ Satisfies R E u := fun hs =>
          ho (hc.mpr ⟨u,hu,extensions_on X (x::xs) t h hu,hs⟩)
        simpa using hs
      simp [enumerate,ho,empty]

/-- Starting from the smallest remaining taxon yields every compatible
canonical rooted tree on the full leaf set, exactly once. -/
theorem all_solutions {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (a : ℕ) (h : Admissible X xs (.leaf a)) :
    (enumerate (prefixOracle oracle R E) xs (.leaf a)).Nodup ∧
    ∀ u, u ∈ enumerate (prefixOracle oracle R E) xs (.leaf a) ↔
      u.on X ∧ Satisfies R E u := by
  classical
  simp only [enumerate_exact oracle X buildCorrect prefixProperty R E hr hq xs (.leaf a) h]
  refine ⟨(extensions_nodup xs h.2.2.1 (.leaf a) ?_).filter _,?_⟩
  · intro x hx mem
    exact (lt_irrefl x) (h.2.2.2.2.1 x hx x mem)
  · intro u
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hext,hs⟩
      exact ⟨extensions_on X xs (.leaf a) h hext,hs⟩
    · rintro ⟨hon,hs⟩
      refine ⟨(prefixProperty X xs (.leaf a) h u hon).mp ?_,hs⟩
      simp [leaf_triples_empty]

end NearAnchor
