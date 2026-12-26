module

public import RareLandscape.Tree

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

open SimpleGraph

variable [Fintype V]

noncomputable def treeEdges (T : Tree X V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ T.shape.edgeSet)

noncomputable def treeBoundary (T : Tree X V) (U : Finset V) : Finset (Sym2 V) := by
  classical
  exact (treeEdges T).filter fun e =>
    (∃ v ∈ U, v ∈ e) ∧ ∃ w ∉ U, w ∈ e

noncomputable def treeComponents (T : Tree X V) (U : Finset V) : ℕ :=
  Nat.card (T.shape.induce (↑U : Set V)).ConnectedComponent

private lemma edge_eq (T : Tree X V) [DecidableRel T.shape.Adj] :
    treeEdges T = T.shape.edgeFinset := by
  ext e
  simp [treeEdges]

private lemma forest_size (T : Tree X V) (U : Finset V) :
    (treeEdges T ∩ U.sym2).card + treeComponents T U = U.card := by
  classical
  suffices aux : ∀ s : Set V, (T.shape.edgeFinset ∩ s.toFinset.sym2).card +
      Nat.card (T.shape.induce s).ConnectedComponent = Nat.card s by
    rw [edge_eq]
    simpa [treeComponents,Nat.card_eq_fintype_card] using aux (↑U : Set V)
  intro s
  have h := (T.isTree.isAcyclic.induce s).ncard_edgeSet_add_card_connectedComponent
  have m := congrArg Finset.card (map_edgeFinset_induce (G := T.shape) (s := s))
  rw [card_map,edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at m
  rwa [← m]

private lemma edge_degrees (T : Tree X V) (U : Finset V) :
    (∑ v ∈ U, (T.shape.neighborSet v).ncard) =
      (treeBoundary T U).card + 2 * (treeEdges T ∩ U.sym2).card := by
  classical
  have hv (v : V) : (T.shape.neighborSet v).ncard =
      ∑ e ∈ treeEdges T, if v ∈ e then 1 else 0 := by
    rw [← card_filter,edge_eq,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree,
      ← card_neighborFinset_eq_degree,neighborFinset_def,Set.toFinset_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  simp_rw [hv]
  rw [sum_comm,treeBoundary,card_filter,show treeEdges T ∩ U.sym2 =
    (treeEdges T).filter (· ∈ U.sym2) by ext; simp,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : T.shape.Adj x y := by simpa [treeEdges] using he
    have hxy := adj.ne
    rw [← card_filter]
    have eq : U.filter (· ∈ s(x,y)) =
        (if x ∈ U then {x} else ∅) ∪ (if y ∈ U then {y} else ∅) := by
      ext z
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx,hy,Sym2.mem_iff] <;> grind
    rw [eq]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [hx,hy,hxy,Sym2.mem_iff,and_or_left,exists_or]

lemma treeBoundary_lower (T : Tree X V) (U : Finset V) (hU : U.Nonempty)
    (hi : ∀ x, T.leaf x ∉ U) : U.card + 2 ≤ (treeBoundary T U).card := by
  classical
  have h : (∑ v ∈ U, (T.shape.neighborSet v).ncard) = 3 * U.card := by
    rw [mul_comm,show U.card * 3 = ∑ _ ∈ U, (3:ℕ) by simp]
    apply sum_congr rfl
    rintro v hv
    apply T.other_degree
    rintro ⟨x,rfl⟩
    exact hi x hv
  have hp : 0 < treeComponents T U := by
    obtain ⟨v,hv⟩ := hU
    let _ : Nonempty (↑U : Set V) := ⟨⟨v,hv⟩⟩
    unfold treeComponents
    exact Nat.card_pos
  rw [edge_degrees] at h
  have := forest_size T U
  omega

lemma mem_treeBoundary (T : Tree X V) (U : Finset V) (u v : V) :
    s(u,v) ∈ treeBoundary T U ↔ T.shape.Adj u v ∧
      ((u ∈ U ∧ v ∉ U) ∨ (u ∉ U ∧ v ∈ U)) := by
  classical
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [treeBoundary,treeEdges,Sym2.mem_iff,and_or_left,exists_or,hu,hv]

def unarc (e : V × V) : Sym2 V := s(e.1,e.2)

omit [Fintype V] in
lemma unarc_inj (T : Tree X V) : Set.InjOn unarc (↑T.arcs : Set (V × V)) := by
  rintro ⟨x,y⟩ hx ⟨a,b⟩ hy he
  simp only [unarc, Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact False.elim (arc_asymm T hx hy)

lemma mem_treeEdges (T : Tree X V) (x y : V) :
    s(x,y) ∈ treeEdges T ↔ T.shape.Adj x y := by simp [treeEdges]

lemma treeEdges_image (T : Tree X V) : T.arcs.image unarc = treeEdges T := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_treeEdges,mem_image]
    constructor
    · rintro ⟨⟨u,v⟩,h,he⟩
      have ha := ((arc_iff T u v).mp h).1
      simp only [unarc,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha
      · exact ha.symm
    · intro h
      rcases arc_adj T h with h | h
      · exact ⟨_,h,rfl⟩
      · exact ⟨_,h,Sym2.eq_swap⟩

def flipEdges (T : Tree X V) (η : V → Bool) : Finset (Sym2 V) :=
  (T.arcs.filter fun f => η f.1 ≠ η f.2).image unarc

omit [Fintype V] in
lemma flip_card (T : Tree X V) (η : V → Bool) :
    (flipEdges T η).card = numFlips T η := by
  rw [flipEdges,card_image_of_injOn ((unarc_inj T).mono (filter_subset _ _)),card_filter]
  simp [numFlips]

omit [Fintype V] in
lemma mem_flip (T : Tree X V) (η : V → Bool) (x y : V) :
    s(x,y) ∈ flipEdges T η ↔ T.shape.Adj x y ∧ η x ≠ η y := by
  rw [flipEdges,mem_image]
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    have had := ((arc_iff T a b).mp ha).1
    simp only [unarc,Sym2.eq_iff] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨had,hb⟩
    · exact ⟨had.symm,Ne.symm hb⟩
  · rintro ⟨ha,hb⟩
    rcases arc_adj T ha with h | h
    · exact ⟨(x,y),mem_filter.mpr ⟨h,hb⟩,rfl⟩
    · exact ⟨(y,x),mem_filter.mpr ⟨h,Ne.symm hb⟩,Sym2.eq_swap⟩

end RareLandscapeProof
