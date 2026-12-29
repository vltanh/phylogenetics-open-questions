module

public import LevelOneCover.Realize

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

/-- `lem:setup` -/
theorem display_representatives (N T : Network) (h : N.Phylo) :
    (T ∈ N.byRouting ↔ N.TreeDisplay T) ∧
      (T ∈ N.localTrees ↔ N.TreeDisplay T) ∧ (T ∈ N.residuals ↔ N.Display T) := by
  exact ⟨h.routed,h.trees,h.residuals⟩

/-- `lem:residuals` -/
theorem display_transitive (N M T : Network) (a : N.Display M) (d : M.Display T) :
    N.Display T := by
  exact a.trans d

/-- `lem:effective` -/
theorem row_length (b : Bool) (N : Network) (S : List Pair) (h : N.Phylo)
    (s : effective b N S) :
    S.length + (advanceAll b N S).arcs.card ≤ N.arcs.card ∧
      ((advanceAll b N S).arcs = ∅ → Row b N S) := by
  exact ⟨h.length_bound s,h.row s⟩

/-- `lem:survivor` -/
theorem prescribe_leaf (b : Bool) (N : Network) (S : List Pair) (x : ℕ)
    (h : N.Phylo) (s : Row b N S) (l : x ∈ N.leaves) :
    ∃ I, Row b N I ∧ (advanceAll b N I).root = x := by
  exact s.designate h l

/-- `lem:survivor` -/
theorem survivor_alignment (b : Bool) (N T : Network) (h : N.Phylo) (t : T.Phylo)
    (m : T.leaves ⊆ N.leaves) :
    (∃ S, Row b N S ∧ (advanceAll b T S).arcs = ∅) ↔ Aligned b N T := by
  exact ⟨fun ⟨_,s,r⟩ => s.align h t m r,fun ⟨_,s,r,_⟩ => ⟨_,s,r⟩⟩

/-- `lem:small` -/
theorem small_targets (b : Bool) (N T : Network) (h : N.Phylo) (t : T.Phylo)
    (o : T.OneParent) (m : T.leaves ⊆ N.leaves) (q : T.leaves.card ≤ 2)
    (r : ∃ S, Row b N S) : Aligned b N T := by
  obtain ⟨_,s⟩ := r
  exact h.tiny s t o m q

/-- `lem:markers` -/
theorem tree_mark (b : Bool) (T : Network) (p : Pair) (h : T.Phylo) (o : T.OneParent) :
    (advance b T p).leaves = T.mark T.leaves p := by
  have c : Current T T.leaves T := ⟨h,o,rfl,Subset.rfl,rfl⟩
  exact c.marked b p

/-- `lem:choice` -/
theorem survivor_cover_bound (b : Bool) (N : Network) (h : N.Phylo)
    (f : FiniteOrchardCover b N) :
    ∃ F : Finset (List Pair), F.card ≤ N.routings.card * (2 ^ N.leaves.card - 1) ∧
      (∀ S ∈ F, Row b N S) ∧ ∀ T, N.Shows T → ∃ S ∈ F,
        (advanceAll b T S).arcs = ∅ ∧ (advanceAll b N S).root = (advanceAll b T S).root := by
  exact h.bounded (h.shows_cover.mp f)

/-- `thm:trap` -/
theorem finite_iff_trap_free (b : Bool) (N : Network) (h : N.Phylo) :
    FiniteOrchardCover b N ↔ ¬Obstructed b N := by
  exact h.shows_cover.trans h.criterion

/-- `thm:trap` -/
theorem failed_mask (b : Bool) (N : Network) (A : Finset Arc) (Y : Finset ℕ)
    (h : N.Phylo) (a : A ∈ N.routings) (m : Y ∈ N.leaves.powerset.erase ∅) :
    ¬Joint b N (N.readout A Y) ↔
      ∃ F, Trap b N (N.readout A N.leaves) Y F ∧
        F.card ≤ 2 ^ (N.arcs.card + N.leaves.card) := by
  obtain ⟨c,e⟩ := h.as_mask a m
  rw [← h.trapped c]
  constructor
  · rintro ⟨F,f⟩
    exact ⟨F,f,by simpa only [e] using f.size⟩
  exact fun ⟨F,f,_⟩ => ⟨F,f⟩

/-- `thm:dp` -/
theorem certificate_form (b : Bool) (N : Network) (h : N.Phylo) :
    FiniteOrchardCover b N ↔ ∀ A ∈ N.routings, ∀ Y ∈ N.leaves.powerset.erase ∅,
      ∃ S, S.length ≤ N.arcs.card ∧ effective b N S ∧
        (advanceAll b N S).arcs = ∅ ∧ (advanceAll b (N.readout A Y) S).arcs = ∅ := by
  rw [h.shows_cover,h.mask_cover]
  constructor
  · intro f A a Y m
    obtain ⟨S,s,q⟩ := f A a Y m
    exact ⟨S,by have := h.length_bound s.2.1; omega,s.2.1,s.2.2,q⟩
  intro f A a Y m
  obtain ⟨S,_,s,t,q⟩ := f A a Y m
  exact ⟨S,h.row s t,q⟩

/-- `thm:dp` -/
theorem mask_decision (b : Bool) (N : Network) (h : N.Phylo) :
    (maskTest b N = true ↔ FiniteOrchardCover b N) ∧
      (routedTest b N = true ↔ FiniteOrchardCover b N) ∧
      (coverTest b N = true ↔ FiniteOrchardCover b N) := by
  exact ⟨h.masks.trans h.shows_cover.symm,h.routedTest b,h.test_cover.trans h.shows_cover.symm⟩

/-- `thm:dp` -/
theorem state_count (N : Network) :
    N.routings.card * N.residuals.card * N.leaves.powerset.card ≤
      2 ^ (N.ambiguous.card + N.arcs.card + N.leaves.card) := by
  exact mask_bound N

/-- `thm:bridge` -/
theorem cut_factorization (b : Bool) (B H : Network) (x : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    FiniteOrchardCover b (B.fill x H) ↔ FiniteOrchardCover b B ∧ FiniteOrchardCover true H := by
  rw [(l.phylo h g).shows_cover,h.shows_cover,g.shows_cover,l.cover h g r]

/-- `thm:bridge` -/
theorem bounded_cut_factorization (b : Bool) (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Phylo) (g : H.Phylo) (r : B.root ≠ x) :
    TestedThrough b (B.fill x H) k ↔ TestedThrough b B k ∧ TestedThrough true H k := by
  cases k with
  | zero =>
    have z (b : Bool) (N : Network) : TestedThrough b N 0 := by
      intro T d k
      exact ((Nat.not_le.mpr (card_pos.mpr d.1.toClean.leaves)) k).elim
    exact iff_of_true (z _ _) ⟨z _ _,z _ _⟩
  | succ k =>
    rw [(l.phylo h g).through,h.through,g.through,l.supply h g r (by omega)]

/-- `thm:classification` -/
theorem orchard_characterization (b : Bool) (N : Network) :
    Assembled b N ↔ N.Phylo ∧ FiniteOrchardCover b N := by
  rw [assembled_iff]
  exact and_congr_right fun h => h.shows_cover.symm

lemma width_pos {k : ℕ} (a : Width k N) : 1 ≤ k := by
  induction a with
  | base h _ q => exact (card_pos.mpr h.toClean.leaves).trans_le q
  | join _ _ _ _ ih _ => exact ih

/-- `cor:width` -/
theorem obstruction_width (b : Bool) (N : Network) (k : ℕ)
    (a : Width k N) : TestedThrough b N k ↔ FiniteOrchardCover b N := by
  obtain ⟨h,g⟩ := a.controls (b := b) (width_pos a)
  exact h.through.trans (g.trans h.shows_cover.symm)

/-- `cor:width` -/
theorem failure_interval (b : Bool) (N : Network) (k : ℕ) (a : Width k N)
    (r : ∃ S, Row b N S) (f : ¬FiniteOrchardCover b N) :
    ∃ T, N.Shows T ∧ 3 ≤ T.leaves.card ∧ T.leaves.card ≤ k ∧
      ∀ S, Row b N S → (advanceAll b T S).arcs ≠ ∅ := by
  have z := mt (obstruction_width b N k a).mp f
  unfold TestedThrough at z
  push Not at z
  obtain ⟨T,d,q,t⟩ := z
  refine ⟨T,d,?_,q,fun S m => (t S m).ne_empty⟩
  by_contra no
  obtain ⟨S,m,e,_⟩ := small_targets b N T (a.controls (b := b) (width_pos a)).1 d.1 d.2.1 d.2.2.1
    (by omega) r
  exact (t S m).ne_empty e

/-- `lem:alltrees` -/
theorem phylogenetic_tree_cover (b : Bool) (N : Network) (h : N.Phylo) (o : N.OneParent) :
    FiniteOrchardCover b N ∧ ∀ T, N.Shows T → Aligned b N T := by
  exact ⟨h.tree_cover o,fun _ d => h.serves_tree o d⟩

/-- `cor:realize` -/
theorem reachable_switchings (b : Bool) (N : Network) (h : N.Phylo)
    (a : ∀ A ∈ N.routings, ∃ S, effective b N S ∧ advanceAll b N S = N.readout A N.leaves) :
    FiniteOrchardCover b N := by
  exact h.realize a

end
end LevelOneCover
