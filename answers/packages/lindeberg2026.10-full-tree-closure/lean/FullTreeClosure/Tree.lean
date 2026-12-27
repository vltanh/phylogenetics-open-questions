module

public import FullTreeClosure.Cycles
public import FullTreeClosure.Semantic

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Cherry
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Hierarchy X} {x y : X} {p q : Label X} {s t : Finset X}

variable [Fact (Fintype.card X ≠ 2)]

variable {c e : Cherry H}


lemma retained_seen (h : q ∈ retained H s) (k : ¬ Small H s) (g : x ∈ s) :
    Seen (Plus (treeArcs H)) x q := by
  obtain ⟨t,rfl,_⟩ := retained_mem.mp h
  obtain ⟨p,hp,j⟩ := retained_covers t k g
  exact ⟨p,path_plus (tree_support _ _) (cycle_path hp h k),j⟩

lemma alternate_precedes (c : Cherry H) :
    Plus (treeArcs H) (alternate c) (omitted c) := by
  apply plus_cross (tree_support H _)
  intro x hx
  rcases edge_mem.mp hx with rfl|rfl
  · exact ⟨_,plus_raw (raw_omitted c),right_mem c⟩
  exact seen_self (tree_support _ _) (edge_mem.mpr (.inr rfl))

lemma tree_seen (H : Hierarchy X) (q : Label X) (x : X) (g : x ∈ lca H q) :
    Seen (Plus (treeArcs H)) x q := by
  by_cases m : q.val ∈ H.clusters
  · exact seen_self (tree_support _ _) ((law H q).2.2 _ m Subset.rfl g)
  have t := wide_of_nonmember m
  by_cases k : Small H (lca H q)
  · obtain ⟨c,j,a⟩ := direct (.inr k)
    obtain ⟨_,_,f⟩ := k
    rcases mem_union.mp (small_cover t a f g) with u|u
    · exact seen_self (tree_support _ _) u
    exact ⟨_,plus_raw (raw_tree.mpr ⟨t,j.symm⟩),u⟩
  by_cases b : Dropped H q
  · obtain ⟨c,rfl⟩ := b
    rw [(omission c).2] at k g
    exact seen_push (retained_seen (alternate_kept c) k g) (alternate_precedes c)
  exact retained_seen (retained_mem.mpr ⟨t,rfl,b⟩) k g

lemma tree_generates (H : Hierarchy X) :
    Generates (family H).profile.rel (treeArcs H) :=
  ⟨tree_faithful H,(family H).same (tree_restricted H) (tree_support H) (tree_seen H)⟩

end

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma tiny_case (H : Hierarchy X) (n : Fintype.card X = 2) :
    Generates (family H).profile.rel {(both n,both n)} := by
  let A : Finset (Comparison X) := {(both n,both n)}
  have self : Raw A (both n) (both n) := mem_singleton_self _
  have f : Faithful (family H).profile.rel A := by
    intro p q h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp h)
    exact ⟨rel_self ((family H).true_label _),fun _ => rel_self ((family H).true_label _),
      fun _ => .refl⟩
  have t (p : Label X) : p.val.card = 1 ∨ p = both n := by
    refine (size_label p).imp_right ?_
    intro h
    apply Subtype.ext
    exact eq_of_subset_of_card_le (subset_univ _) (card_univ.trans (n.trans h.symm)).le
  have hs (p : Label X) : Supported A p := by
    rcases t p with k|rfl
    · exact .inl k
    exact (raw_support self).1
  refine ⟨f,(family H).same (fun _ _ e => (f _ _ e).1) hs ?_⟩
  intro p x hx
  apply seen_self (hs p)
  have k : p.val ∈ H.clusters := by
    rcases t p with j|rfl
    · obtain ⟨y,a⟩ := card_eq_one.mp j
      rw [a]
      exact H.hasSingleton _
    exact H.hasTop
  exact (law H p).2.2 _ k Subset.rfl hx

/-- `thm:tree` A cycle covers each retained target. A cherry supplies its omitted target. -/
theorem full_tree_generator_exists
    (h : Hierarchy X) :
    ∃ arcs : Finset (Comparison X),
      Realizes h.clusters arcs ∧ SameClosure h.clusters arcs ∧ arcs.card = Budget h := by
  by_cases g : Fintype.card X = 2
  · have hgen := tiny_case h g
    exact ⟨_,(family h).realizes_iff.mpr hgen.1,(family h).same_iff.mpr hgen.2,
      by rw [Budget,ite_eq_left g,card_singleton]⟩
  have : Fact (Fintype.card X ≠ 2) := ⟨g⟩
  have hgen := tree_generates h
  exact ⟨_,(family h).realizes_iff.mpr hgen.1,(family h).same_iff.mpr hgen.2,tree_card h⟩

lemma layout_minimum {C : Finset (Finset X)} [Nonempty X] {n : ℕ} (L : Layout C)
    (k : ∀ A, SameClosure C A → n ≤ A.card)
    (t : ∃ A, Realizes C A ∧ SameClosure C A ∧ A.card = n) :
    NetworkOrder (Full C) ∧ Minimum (Full C) n := by
  rw [L.full_eq]
  have net := profile_network L.profile
  obtain ⟨A,f,s,e⟩ := t
  exact ⟨net,minimum_of_optimum net ⟨fun _ h => k _ (L.same_iff.mpr h),A,
    ⟨L.realizes_iff.mp f,L.same_iff.mp s⟩,e⟩⟩

/-- `thm:tree` Minimum over realizable subrelations for the classical DAG closure. -/
theorem tree_minimum (h : Hierarchy X) : Minimum (Full h.clusters) (Budget h) := by
  obtain ⟨x,_⟩ := h.nonempty _ h.hasTop
  have : Nonempty X := ⟨x⟩
  exact (layout_minimum (family h) (full_tree_generator_lower_bound h)
    (full_tree_generator_exists h)).2

end FullTreeClosureDraft.Proof
