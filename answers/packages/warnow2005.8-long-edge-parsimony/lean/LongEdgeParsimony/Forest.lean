module
public import LongEdgeParsimony.Defs

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

private lemma edge_eq (T : LongEdgeParsimony.BinaryTree V) [DecidableRel T.graph.Adj] :
    Edges T = T.graph.edgeFinset := by
  ext e
  simp [Edges]

private lemma forest_size (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    (Edges T ∩ U.sym2).card + Components T U = U.card := by
  classical
  suffices aux : ∀ s : Set V, (T.graph.edgeFinset ∩ s.toFinset.sym2).card +
      Nat.card (T.graph.induce s).ConnectedComponent = Nat.card s by
    rw [edge_eq]
    simpa [Components,Nat.card_eq_fintype_card] using aux (↑U : Set V)
  intro s
  have h := (T.isTree.isAcyclic.induce s).ncard_edgeSet_add_card_connectedComponent
  have m := congrArg Finset.card (map_edgeFinset_induce (G := T.graph) (s := s))
  rw [card_map,edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at m
  rwa [← m]

private lemma edge_degrees (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    (∑ v ∈ U, (T.graph.neighborSet v).ncard) =
      (Boundary T U).card + 2 * (Edges T ∩ U.sym2).card := by
  classical
  have hv (v : V) : (T.graph.neighborSet v).ncard =
      ∑ e ∈ Edges T, if v ∈ e then 1 else 0 := by
    rw [← card_filter,edge_eq,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,
      ← card_neighborFinset_eq_degree,neighborFinset_def,Set.toFinset_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  simp_rw [hv]
  rw [sum_comm,Boundary,card_filter,show Edges T ∩ U.sym2 =
    (Edges T).filter (· ∈ U.sym2) by ext; simp,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : T.graph.Adj x y := by simpa [Edges] using he
    have hxy := adj.ne
    rw [← card_filter]
    have eq : U.filter (· ∈ s(x,y)) =
        (if x ∈ U then {x} else ∅) ∪ (if y ∈ U then {y} else ∅) := by
      ext z
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx,hy,Sym2.mem_iff] <;> grind
    rw [eq]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [hx,hy,hxy,Sym2.mem_iff,and_or_left,exists_or]

/-- Boundary and forest identity for an arbitrary set of vertices. -/
theorem boundary_identity (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    (Boundary T U).card + 2 * (U ∩ Leaves T).card = U.card + 2 * Components T U := by
  classical
  have h : (∑ v ∈ U, (T.graph.neighborSet v).ncard) + 2 * (U ∩ Leaves T).card =
      3 * U.card := by
    rw [show U ∩ Leaves T = U.filter (· ∈ Leaves T) by ext; simp,
      card_filter,mul_sum,← sum_add_distrib,mul_comm,show U.card * 3 = ∑ _ ∈ U, (3:ℕ) by simp]
    apply sum_congr rfl
    intro v _
    have hb := T.binary v
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    have e : v ∈ Leaves T ↔ (T.graph.neighborSet v).ncard = 1 := by
      rw [Leaves,mem_filter]
      simp only [mem_univ,true_and]
    rcases hb with h|h <;> simp only [e,h] <;> norm_num
  rw [edge_degrees] at h
  have := forest_size T U
  omega

/-- Vertex count of a finite unrooted binary tree. -/
theorem vertex_count (T : LongEdgeParsimony.BinaryTree V) :
    Fintype.card V + 2 = 2 * (Leaves T).card := by
  classical
  have b : Boundary T univ = ∅ := by ext; simp [Boundary]
  have f := forest_size T univ
  have e := T.isTree.ncard_edgeSet_add_one
  rw [edge_eq,sym2_univ,inter_univ,edgeFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,card_univ] at f
  rw [Nat.card_eq_fintype_card (α := V)] at e
  have h := boundary_identity T univ
  rw [b,card_empty,univ_inter,card_univ] at h
  omega

end LongEdgeParsimonyProof
