module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoining
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst
open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open scoped Classical

structure GeneTree (X V : Type*) [Fintype V] where
  graph : SimpleGraph V
  label : X → V
  binary : @IsBinaryPhylogeneticTree X V _ graph (Classical.decRel _) label

variable {X V : Type*} [Fintype X] [Fintype V]
def GeneTree.distance (T : GeneTree X V) (i j : X) : ℝ :=
  T.graph.dist (T.label i) (T.label j)

omit [Fintype X] in
theorem GeneTree.distance_symm (T : GeneTree X V) (i j : X) : T.distance i j=T.distance j i := by
  simp [GeneTree.distance,SimpleGraph.dist_comm]
omit [Fintype X] in
@[simp] theorem GeneTree.distance_self (T : GeneTree X V) (i : X) : T.distance i i=0 := by
  simp [GeneTree.distance]

/-- Handshaking in a degree-one/degree-three tree. -/
theorem internal_vertex_count {G : SimpleGraph V} [DecidableRel G.Adj]
    {ι : X→V} (T : IsBinaryPhylogeneticTree G ι) :
    let L := univ.image ι
    (univ\L).card+2=Fintype.card X := by
  classical
  let L := univ.image ι
  have ls : L.card=Fintype.card X := by simp [L,Finset.card_image_of_injective _ T.2.1]
  have he : G.edgeFinset.card+1=Fintype.card V := T.1.card_edgeFinset
  have hi : ∑v∈univ\L,G.degree v=(univ\L).card*3 := by
    calc _ = ∑_v∈univ\L,3 := by
              apply sum_congr rfl; intro i h; apply T.2.2.2
              simpa [L] using (mem_sdiff.mp h).2
         _ = _ := by simp
  have hl : ∑v∈L,G.degree v=L.card := by
    calc _ = ∑_v∈L,1 := by apply sum_congr rfl; intro i h; exact (T.2.2.1 i).mpr (by simpa [L] using h)
         _ = _ := by simp
  have hu := sum_sdiff (s₁:=L) (s₂:=univ) (f:=fun v => G.degree v) (subset_univ L)
  rw [hi,hl,G.sum_degrees_eq_twice_card_edges] at hu
  have sz := Finset.card_sdiff_add_card_eq_card (subset_univ L)
  change (univ\L).card+2=Fintype.card X
  simp only [card_univ] at sz
  omega

theorem GeneTree.distance_range (T : GeneTree X V) (n : 4≤Fintype.card X) {i j : X} (ne : i≠j) :
    T.distance i j∈Set.Icc 2 ((Fintype.card X:ℝ)-1) := by
  classical
  let G := T.graph
  let ι := T.label
  have tree : IsBinaryPhylogeneticTree G ι := T.binary
  have lower : 1<G.dist (ι i) (ι j) := by
    apply tree.1.connected.one_lt_dist_of_ne_of_not_adj (tree.2.1.ne ne)
    intro adj
    have sides := side_swap (ι:=ι) tree.1 adj
    rw [side_leaf tree adj,side_leaf tree adj.symm] at sides
    have ss := congrArg Finset.card sides
    rw [Finset.card_singleton,Finset.card_sdiff_of_subset (Finset.subset_univ _),card_univ,Finset.card_singleton] at ss
    omega
  obtain ⟨p,path,plen⟩ := tree.1.connected.exists_path_of_dist (ι i) (ι j)
  let L := univ.image ι
  have contain : p.support.toFinset⊆ insert (ι i) (insert (ι j) (univ\L)) := by
    intro v h
    by_cases a : v=ι i
    · simp [a]
    by_cases b : v=ι j
    · simp [b]
    simp only [mem_insert,a,b,false_or,mem_sdiff,mem_univ,true_and]
    intro inL
    have hv : G.degree v=1 := (tree.2.2.1 v).mpr (by simpa [L] using inL)
    obtain ⟨w,_,uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    exact path.isTrail.notMem_support_of_subsingleton_neighborSet a b
      (fun _ h₁ _ h₂ => (uniq _ h₁).trans (uniq _ h₂).symm) (List.mem_toFinset.mp h)
  have hcard := Finset.card_le_card contain
  have cap := internal_vertex_count tree
  change (univ\L).card+2=Fintype.card X at cap
  have c1 := Finset.card_insert_le (ι i) (insert (ι j) (univ\L))
  have c2 := Finset.card_insert_le (ι j) (univ\L)
  rw [List.toFinset_card_of_nodup path.support_nodup,SimpleGraph.Walk.length_support,plen] at hcard
  have upper : G.dist (ι i) (ι j)+1 ≤ Fintype.card X := by omega
  constructor
  · change (2:ℝ)≤(G.dist (ι i) (ι j):ℝ)
    exact_mod_cast (show 2≤G.dist (ι i) (ι j) by omega)
  · change (G.dist (ι i) (ι j) : ℝ) ≤ _
    have H : (G.dist (ι i) (ι j) : ℝ) + 1 ≤ Fintype.card X := by exact_mod_cast upper
    linarith

end NJst
