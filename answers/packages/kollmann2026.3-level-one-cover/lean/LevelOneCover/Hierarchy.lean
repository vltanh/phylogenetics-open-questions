module

public import LevelOneCover.Projection

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Clean.joined (h : N.Clean) (p : N.Reaches x y) (q : N.Reaches y x) : x = y := by
  by_contra n
  exact h.acyc _ ((strict_of_ne p n).trans (strict_of_ne q (Ne.symm n)))

lemma Phylo.by_cluster (h : N.Phylo) (o : N.OneParent) (m : y ∈ N.nodes) :
    N.Reaches x y ↔ N.cluster N.leaves y ⊆ N.cluster N.leaves x := by
  constructor
  · intro p v t
    obtain ⟨a,q⟩ := mem_cluster.mp t
    exact mem_cluster.mpr ⟨a,p.trans q⟩
  intro d
  obtain ⟨z,j,p⟩ := h.toClean.sink m
  have q := (mem_cluster.mp (d (mem_cluster.mpr ⟨j,p⟩))).2
  rcases o.compare q p with a|a
  · exact a
  rcases a.cases_head with e|⟨u,f,s⟩
  · rw [e]
  obtain ⟨v,g,n⟩ := h.fork o f
  obtain ⟨w,i,l⟩ := h.toClean.sink g.right
  have t := (mem_cluster.mp (d (mem_cluster.mpr ⟨i,g.desc.trans l⟩))).2
  rcases o.compare (s.trans t) l with k|k
  · exact (h.toClean.no_back f (o.via g k n)).elim
  exact (h.toClean.no_back g (o.via f k n.symm)).elim

lemma Phylo.unique_name (h : N.Phylo) (o : N.OneParent) (m : x ∈ N.nodes) (n : y ∈ N.nodes)
    (d : N.cluster N.leaves x = N.cluster N.leaves y) : x = y :=
  h.toClean.joined ((h.by_cluster o n).mpr d.symm.subset) ((h.by_cluster o m).mpr d.subset)

lemma Phylo.copy_cluster (h : N.Phylo) (x : ℕ) (m : x ∈ N.nodes)
    (k : N.deck N.leaves ⊆ M.deck M.leaves) :
    ∃ y ∈ M.nodes, N.cluster N.leaves x = M.cluster M.leaves y := by
  obtain ⟨z,l,p⟩ := h.toClean.sink m
  obtain ⟨a,y,d⟩ := (mem_deck M.leaf_nodes).mp (k (cluster_deck Subset.rfl p l))
  rw [← d] at a
  obtain ⟨v,t⟩ := a
  obtain ⟨i,q⟩ := mem_cluster.mp t
  exact ⟨y,starts q (M.leaf_nodes i),d.symm⟩

lemma Phylo.copy_edge (h : N.Phylo) (o : N.OneParent) (g : M.Phylo) (p : M.OneParent)
    (k : M.deck M.leaves ⊆ N.deck N.leaves) (f : N.E x y) (n : b ∈ M.nodes)
    (d : N.cluster N.leaves x = M.cluster M.leaves a)
    (e : N.cluster N.leaves y = M.cluster M.leaves b) : M.E a b := by
  have q := (h.by_cluster o f.right).mp f.desc
  rw [d,e] at q
  rcases ((g.by_cluster p n).mpr q).cases_tail with t|⟨w,i,j⟩
  · exact (h.toClean.ne f (h.unique_name o f.left f.right (by rw [d,e,t]))).elim
  obtain ⟨z,m,l⟩ := g.copy_cluster w j.left k
  have s := (g.by_cluster p j.left).mp i
  have t := (g.by_cluster p j.right).mp j.desc
  rw [l,←d] at s
  rw [←e,l] at t
  have v := (h.by_cluster o f.right).mpr t
  have ne : z ≠ y := by
    rintro rfl
    exact g.toClean.ne j (g.unique_name p j.left j.right (l.trans e))
  have eq := h.toClean.joined ((h.by_cluster o m).mpr s) (o.via f v ne)
  have ma := starts i j.left
  have r := g.unique_name p ma j.left (by rw [←d,l,eq])
  exact r.symm ▸ j

lemma Phylo.top_cluster (h : N.Phylo) : N.cluster N.leaves N.root = N.leaves := by
  ext y
  rw [mem_cluster]
  exact and_iff_left_of_imp fun l => h.conn y (N.leaf_nodes l)

lemma tip_cluster (l : x ∈ N.leaves) : N.cluster N.leaves x = {x} := by
  ext y
  rw [mem_cluster,mem_singleton]
  exact ⟨fun a => (leaf_stop l a.2).symm,by rintro rfl;exact ⟨l,.refl⟩⟩

lemma Phylo.name_iso (h : N.Phylo) (o : N.OneParent) (g : M.Phylo) (p : M.OneParent)
    (s : N.leaves = M.leaves) (k : N.deck N.leaves = M.deck M.leaves) : IsoOnLeaves N M := by
  choose! f m c using fun x mx => h.copy_cluster x mx k.subset
  have sur (v : ℕ) (a : v ∈ M.nodes) : ∃ u ∈ N.nodes, f u = v := by
    obtain ⟨u,b,d⟩ := g.copy_cluster v a k.symm.subset
    exact ⟨_,b,g.unique_name p (m u b) a ((c u b).symm.trans d.symm)⟩
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · apply g.unique_name p (m _ (root_mem N)) (root_mem M)
    rw [← c _ (root_mem N),h.top_cluster,g.top_cluster,s]
  · intro u a v b e
    exact h.unique_name o a b (by rw [c u a,c v b,e])
  · intro u a
    have b : u ∈ M.leaves := s ▸ a
    exact g.unique_name p (m u (N.leaf_nodes a)) (M.leaf_nodes b)
      (by rw [← c u (N.leaf_nodes a),tip_cluster a,tip_cluster b])
  · ext v
    rw [mem_image]
    exact ⟨fun ⟨u,a,e⟩ => e ▸ m u a,sur v⟩
  ext ⟨u,v⟩
  rw [mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,a,b⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
    have t : N.E x y := a
    exact h.copy_edge o g p k.symm.subset t (m _ t.right) (c _ t.left) (c _ t.right)
  intro a
  have t : M.E u v := a
  obtain ⟨x,i,rfl⟩ := sur _ t.left
  obtain ⟨y,j,rfl⟩ := sur _ t.right
  exact ⟨(x,y),g.copy_edge p h o k.subset t j (c x i).symm (c y j).symm,rfl⟩

lemma map_path (σ : Perm) (q : N.Reaches x y) : (N.ren σ).Reaches (σ x) (σ y) := by
  induction q with
  | refl => exact .refl
  | tail _ f ih => exact ih.tail ((ren_edge σ).mpr f)

lemma iso_deck (a : IsoOnLeaves N M) : N.deck N.leaves = M.deck M.leaves := by
  have e := iso_leaves a
  obtain ⟨σ,rfl,h⟩ := iso_rep a
  have t (x : ℕ) : (N.ren σ).cluster (N.ren σ).leaves (σ x) = N.cluster N.leaves x := by
    ext y
    rw [e,mem_cluster,mem_cluster]
    refine and_congr_right fun m => ?_
    constructor
    · intro q
      have v := map_path σ.symm q
      rw [ren_symm,Equiv.symm_apply_apply,show σ.symm y = y from
        by rw [Equiv.symm_apply_eq];exact (h _ m).symm] at v
      exact v
    intro q
    have v := map_path σ q
    rw [h _ m] at v
    exact v
  ext K
  rw [mem_deck N.leaf_nodes,mem_deck (N.ren σ).leaf_nodes]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,t u⟩
  rintro ⟨v,rfl⟩
  obtain ⟨u,rfl⟩ := σ.surjective v
  exact ⟨_,(t u).symm⟩

lemma deck_cover (q : N.deck N.leaves ⊆ M.deck M.leaves) : N.leaves ⊆ M.leaves := by
  intro x l
  obtain ⟨_,u,f⟩ := (mem_deck M.leaf_nodes).mp (q (cluster_deck Subset.rfl (.refl : N.Reaches x x) l))
  have s : x ∈ M.cluster M.leaves u := by rw [f];exact mem_cluster.mpr ⟨l,.refl⟩
  exact (mem_cluster.mp s).1

lemma OneParent.ren (o : N.OneParent) (σ : Perm) : (N.ren σ).OneParent := by
  intro a b c e f
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨y,rfl⟩ := σ.surjective b
  obtain ⟨z,rfl⟩ := σ.surjective c
  exact congrArg σ (o ((ren_edge σ).mp e) ((ren_edge σ).mp f))

end
end Network

open Network

/-- `lem:setup` -/
theorem hierarchy_iso (T U : Network) (t : T.Phylo) (o : T.OneParent) (u : U.Phylo) (p : U.OneParent) :
    T.hierarchy T.arcs T.leaves = U.hierarchy U.arcs U.leaves ↔ IsoOnLeaves T U := by
  refine ⟨fun eq => t.name_iso o u p ?_ eq,iso_deck⟩
  exact Subset.antisymm (deck_cover eq.subset) (deck_cover eq.symm.subset)

/-- `lem:setup` -/
theorem displayed_tree_iso (N T : Network) (h : N.Phylo) :
    N.Shows T ↔ ∃ U ∈ N.byRouting, IsoOnLeaves U T := by
  constructor
  · intro d
    obtain ⟨U,t,c⟩ := d.rep h
    refine ⟨U,h.routed.mpr t,(hierarchy_iso U T c.phylo c.tree d.1 d.2.1).mp ?_⟩
    change U.deck U.leaves = T.deck T.leaves
    rw [c.leaves,c.clusters]
  rintro ⟨U,m,a⟩
  obtain ⟨t,o,d,A,s,e⟩ := (h.routed.mp m).shows h
  have j : T.Phylo ∧ T.OneParent := by
    obtain ⟨σ,rfl,_⟩ := iso_rep a
    exact ⟨t.ren σ,o.ren σ⟩
  refine ⟨j.1,j.2,by rw [iso_leaves a];exact d,A,s,?_⟩
  rw [iso_leaves a,e]
  have z := iso_deck a
  rw [iso_leaves a] at z
  exact z

/-- `lem:binary` -/
theorem binary_displays (N T : Network) (h : N.Binary) : N.Displays T ↔ N.Shows T := by
  rw [displayed_tree_iso N T h.phylo]
  constructor
  · intro d
    obtain ⟨U,t,e,k⟩ := d.rep h
    refine ⟨U,h.phylo.routed.mpr t,(hierarchy_iso U T (h.phylo.display t.display)
      t.single d.1.1.phylo d.1.one).mp ?_⟩
    change U.deck U.leaves = T.deck T.leaves
    rw [e]
    exact k
  rintro ⟨U,m,a⟩
  obtain ⟨t,d,A,s,e⟩ := (h.phylo.routed.mp m).displays h
  have j : T.Tree := by
    obtain ⟨σ,rfl,_⟩ := iso_rep a
    exact ⟨t.1.ren σ,(t.one.ren σ).no_ret⟩
  refine ⟨j,by rw [iso_leaves a];exact d,A,s,?_⟩
  rw [iso_leaves a,e]
  have z := iso_deck a
  rw [iso_leaves a] at z
  exact z

end LevelOneCover
