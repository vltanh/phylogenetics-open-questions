module

public import FullTreeClosure.Recognize
public import FullTreeClosure.Tree

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X V : Type*} [Fintype X] [DecidableEq X] {G : Diagram X V}
    {u v w : V} {p q : Label X} {x : X} {s : Finset X}

section
omit [Fintype X] [DecidableEq X]

lemma ancestor_chain (t : G.Tree) (e : G.Reach u w) (g : G.Reach v w) :
    G.Reach u v ∨ G.Reach v u := by
  induction e with
  | refl => exact .inr g
  | tail f k ih =>
    rcases g.cases_tail with h|⟨_,h,j⟩
    · exact .inl (h ▸ f.tail k)
    obtain rfl := t.2 _ _ _ k j
    exact ih h

lemma tree_lca (t : G.Tree) (p : Label X) : ∃ v, G.Least p v := by
  classical
  obtain ⟨r,f⟩ := t.1
  have ex : ∃ n, ∃ v, G.Common p v ∧ G.rank v = n := ⟨_,r,fun _ _ => f _,rfl⟩
  obtain ⟨v,h,e⟩ := Nat.find_spec ex
  refine ⟨v,h,?_⟩
  intro w g
  obtain ⟨x,hx⟩ := has_point p
  rcases ancestor_chain t (g _ hx) (h _ hx) with k|k
  · exact k
  rcases k.cases_head with rfl|⟨_,j,l⟩
  · exact .refl
  have b := Nat.find_min' ex (show ∃ u, G.Common p u ∧ G.rank u = G.rank w from ⟨w,g,rfl⟩)
  exact ((G.down j).not_ge (e.le.trans (b.trans (reach_rank l)))).elim

lemma reaches_leaf (G : Diagram X V) (u : V) : ∃ x, G.Reach u (G.leaf x) := by
  classical
  have ex : ∃ n, ∃ v, G.Reach u v ∧ G.rank v = n := ⟨_,u,.refl,rfl⟩
  obtain ⟨v,h,e⟩ := Nat.find_spec ex
  have j : ¬ ∃ w, G.edge v w := by
    rintro ⟨w,k⟩
    have b := Nat.find_min' ex (show ∃ a, G.Reach u a ∧ G.rank a = G.rank w
      from ⟨w,h.tail k,rfl⟩)
    exact (G.down k).not_ge (e.le.trans b)
  obtain ⟨x,k⟩ := (G.sinks v).mp j
  exact ⟨x,k.symm ▸ h⟩

end

section
omit [DecidableEq X]

lemma cluster_mem : s ∈ G.clusters ↔ ∃ v, s = G.below v := by
  classical
  simp [Diagram.clusters]

lemma below_mono (h : G.Reach v u) : G.below u ⊆ G.below v :=
  fun _ hx => below_mem.mpr (h.trans (below_mem.mp hx))

lemma tree_laminar (h : G.Tree) :
    G.below u ⊆ G.below v ∨ G.below v ⊆ G.below u ∨ Disjoint (G.below u) (G.below v) := by
  by_cases k : Disjoint (G.below u) (G.below v)
  · exact .inr (.inr k)
  obtain ⟨x,a,b⟩ := not_disjoint_iff.mp k
  rcases ancestor_chain h (below_mem.mp a) (below_mem.mp b) with t|t
  · exact .inr (.inl (below_mono t))
  exact .inl (below_mono t)

end

noncomputable def hierarchy (h : G.Tree) : Hierarchy X where
  clusters := G.clusters
  hasTop := by
    obtain ⟨r,f⟩ := h.1
    exact cluster_mem.mpr ⟨r,Subset.antisymm (fun _ _ => below_mem.mpr (f _)) (subset_univ _)⟩
  hasSingleton x := cluster_mem.mpr ⟨_,(leaf_below G x).symm⟩
  nonempty _ k := by
    obtain ⟨v,rfl⟩ := cluster_mem.mp k
    obtain ⟨x,a⟩ := reaches_leaf G v
    exact ⟨_,below_mem.mpr a⟩
  laminar _ a _ b := by
    obtain ⟨u,rfl⟩ := cluster_mem.mp a
    obtain ⟨v,rfl⟩ := cluster_mem.mp b
    exact tree_laminar h

lemma cluster_law (h : G.Least p v) : LeastCluster G.clusters p (G.below v) := by
  refine ⟨cluster_mem.mpr ⟨v,rfl⟩,fun _ hx => below_mem.mpr (h.1 _ hx),?_⟩
  intro s j k
  obtain ⟨u,rfl⟩ := cluster_mem.mp j
  exact below_mono (h.2 u (fun _ hx => below_mem.mp (k hx)))

lemma tree_full (h : G.Tree) : G.full = Full G.clusters := by
  funext p q
  apply propext
  constructor
  · rintro ⟨_,_,a,b,f⟩
    exact ⟨_,_,cluster_law a,cluster_law b,below_mono f⟩
  rintro ⟨s,t,k,m,e⟩
  obtain ⟨u,a⟩ := tree_lca h p
  obtain ⟨v,b⟩ := tree_lca h q
  obtain rfl := least_eq m (cluster_law b)
  exact ⟨_,_,a,b,a.2 v (fun _ hx => below_mem.mp (e (k.2.1 hx)))⟩

/-- `thm:tree` The tree may have unary vertices and arbitrary outdegrees. -/
theorem rooted_tree_minimum (G : Diagram X V) (h : G.Tree) :
    Minimum G.full (if Fintype.card X = 2 then 1 else
      (Fintype.card X).choose 2 - (G.clusters.filter fun c => c.card = 2).card) := by
  rw [tree_full h]
  exact tree_minimum (hierarchy h)

end FullTreeClosureDraft.Proof
