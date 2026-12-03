module

public import NearAnchor.Insertion

@[expose] public section
namespace NearAnchor
open Finset

theorem extensions_leaves (xs : List ℕ) (t : Tree) {u : Tree}
    (hu : u ∈ extensions xs t) : u.leaves = t.leaves ∪ xs.toFinset := by
  induction xs generalizing t with
  | nil =>
    simp only [extensions,List.mem_singleton] at hu
    subst u
    simp
  | cons x xs ih =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    rw [ih v hu,Tree.inserted_leaves t x hv,List.toFinset_cons]
    ext y
    simp [or_assoc,or_left_comm,or_comm]

theorem pruneMany_extension (xs : List ℕ) (nodup : xs.Nodup) (t : Tree)
    (fresh : ∀ x ∈ xs, x ∉ t.leaves) {u : Tree} (hu : u ∈ extensions xs t) :
    pruneMany xs u = some t := by
  induction xs generalizing t with
  | nil =>
    simp only [extensions,List.mem_singleton] at hu
    subst u
    rfl
  | cons x xs ih =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    have hn := List.nodup_cons.mp nodup
    have hf : ∀ y ∈ xs, y ∉ v.leaves := by
      intro y hy
      rw [Tree.inserted_leaves t x hv]
      simp only [mem_insert,not_or]
      exact ⟨fun eq => hn.1 (eq ▸ hy),fresh y (List.mem_cons_of_mem x hy)⟩
    simp only [pruneMany,ih hn.2 v hf hu,Option.bind_some]
    exact Tree.prune_inserted t x (fresh x (List.mem_cons_self ..)) hv

theorem extensions_parent_unique (xs : List ℕ) (nodup : xs.Nodup) (s t : Tree)
    (freshs : ∀ x ∈ xs, x ∉ s.leaves) (fresht : ∀ x ∈ xs, x ∉ t.leaves)
    {u : Tree} (hs : u ∈ extensions xs s) (ht : u ∈ extensions xs t) : s = t := by
  exact Option.some.inj ((pruneMany_extension xs nodup s freshs hs).symm.trans
    (pruneMany_extension xs nodup t fresht ht))

theorem extensions_nodup (xs : List ℕ) (nodup : xs.Nodup) (t : Tree)
    (fresh : ∀ x ∈ xs, x ∉ t.leaves) : (extensions xs t).Nodup := by
  induction xs generalizing t with
  | nil => simp [extensions]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp nodup
    have hf : ∀ v ∈ t.insertions x, ∀ y ∈ xs, y ∉ v.leaves := by
      intro v hv y hy
      rw [Tree.inserted_leaves t x hv]
      simp only [mem_insert,not_or]
      exact ⟨fun eq => hn.1 (eq ▸ hy),fresh y (List.mem_cons_of_mem x hy)⟩
    apply List.nodup_flatMap.mpr
    refine ⟨fun v hv => ih hn.2 v (hf v hv),?_⟩
    have hlocal := t.insertions_nodup x (fresh x (List.mem_cons_self ..))
    apply (List.pairwise_iff_getElem).mpr
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro u hui huj
    have eq := extensions_parent_unique xs hn.2 _ _
      (hf _ (List.getElem_mem hi)) (hf _ (List.getElem_mem hj)) hui huj
    exact (List.pairwise_iff_getElem.mp hlocal i j hi hj hij) eq

/-- Oracle-pruned depth-first enumeration has precisely the same outputs as
filtering the complete, literal insertion search space. -/
theorem enumerate_eq_filter (oracle : List ℕ → Tree → Bool) (P : Tree → Prop)
    [DecidablePred P] (correct : CompletionOracle oracle P) (xs : List ℕ) (t : Tree) :
    enumerate oracle xs t = (extensions xs t).filter (fun u => decide (P u)) := by
  induction xs generalizing t with
  | nil =>
    have h := correct [] t
    simp only [extensions,List.mem_singleton,exists_eq_left] at h
    by_cases hp : P t
    · have ho : oracle [] t = true := h.mpr hp
      simp [enumerate,extensions,ho,hp]
    · have ho : oracle [] t = false := Bool.eq_false_iff.mpr (fun ht => hp (h.mp ht))
      simp [enumerate,extensions,ho,hp]
  | cons x xs ih =>
    by_cases ho : oracle (x :: xs) t = true
    · simp only [enumerate,ho,↓reduceIte,extensions,List.filter_flatMap]
      apply List.flatMap_congr
      intro u hu
      exact ih u
    · have empty : ((extensions (x :: xs) t).filter (fun u => decide (P u))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu
        have hn : ¬ P u := fun hp => ho ((correct (x :: xs) t).mpr ⟨u,hu,hp⟩)
        simpa using hn
      simp [enumerate,ho,empty]

theorem enumeration_membership (oracle : List ℕ → Tree → Bool) (P : Tree → Prop)
    [DecidablePred P] (correct : CompletionOracle oracle P) (xs : List ℕ) (t u : Tree) :
    u ∈ enumerate oracle xs t ↔ u ∈ extensions xs t ∧ P u := by
  rw [enumerate_eq_filter oracle P correct]
  simp

theorem enumeration_nodup (oracle : List ℕ → Tree → Bool) (P : Tree → Prop)
    [DecidablePred P] (correct : CompletionOracle oracle P) (xs : List ℕ)
    (nodup : xs.Nodup) (t : Tree) (fresh : ∀ x ∈ xs, x ∉ t.leaves) :
    (enumerate oracle xs t).Nodup := by
  rw [enumerate_eq_filter oracle P correct]
  exact (extensions_nodup xs nodup t fresh).filter _

/-- Two outputs suffice to distinguish zero, one and several outputs.
This elementary finite-list fact underlies the solver's uniqueness mode. -/
theorem two_output_classification (L : List Tree) :
    (L.take 2).length = min 2 L.length ∧
    ((L.take 2).length = 0 ↔ L = []) ∧
    ((L.take 2).length = 1 ↔ L.length = 1) ∧
    ((L.take 2).length = 2 ↔ 2 ≤ L.length) := by
  simp only [List.length_take]
  constructor
  · trivial
  constructor
  · rw [← List.length_eq_zero_iff]; omega
  constructor <;> omega

/-- With a finite forbidden set, at most one more output than its size is
needed to find a new solution or establish that all solutions were supplied. -/
theorem another_solution_prefix (L : List Tree) (hn : L.Nodup) (B : Finset Tree) :
    (∃ t ∈ L, t ∉ B) ↔ ∃ t ∈ L.take (B.card+1), t ∉ B := by
  classical
  constructor
  · intro h
    by_contra no
    have sub : (L.take (B.card+1)).toFinset ⊆ B := by
      intro t ht
      by_contra nt
      exact no ⟨t,List.mem_toFinset.mp ht,nt⟩
    have hlen : (L.take (B.card+1)).length ≤ B.card := by
      rw [← List.toFinset_card_of_nodup (hn.take (i := B.card + 1))]
      exact Finset.card_le_card sub
    rw [List.length_take] at hlen
    have small : L.length ≤ B.card+1 := by omega
    have whole : L.take (B.card+1) = L := List.take_of_length_le small
    exact no (whole.symm ▸ h)
  · rintro ⟨t,ht,nt⟩
    exact ⟨t,List.mem_of_mem_take ht,nt⟩

/-- Conservative delay accounting: at depth at most n and branching at most
2n, the ascent and descent between outputs inspect at most 4n² nodes. -/
theorem delay_arithmetic (n k B overhead : ℕ) (nodeCalls : ℕ)
    (hcalls : nodeCalls ≤ 4*n*n) (hlocal : overhead ≤ 2^k*B) :
    nodeCalls*(2^k*B+overhead) ≤ 8*n*n*2^k*B := by
  calc
    nodeCalls*(2^k*B+overhead) ≤ (4*n*n)*(2*(2^k*B)) := by gcongr; omega
    _ = 8*n*n*2^k*B := by ring

end NearAnchor
