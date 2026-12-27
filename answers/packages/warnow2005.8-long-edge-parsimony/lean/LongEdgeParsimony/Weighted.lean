module

public import LongEdgeParsimony.Path

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}



open Decomposition Relation


omit [Fintype V] in
theorem mass_bound (w : Fin b → ℕ) (s : Finset (Sym2 V)) (E : Sym2 V → Net b) :
    cost w (s.biUnion E) ≤ ∑ e ∈ s, cost w (E e) := by
  induction s using Finset.induction_on with
  | empty => simp [cost]
  | @insert e s h ih =>
    rw [biUnion_insert,sum_insert h]
    exact (cost_union w _ _).trans (Nat.add_le_add_left ih _)

theorem weighted_sum (T : LongEdgeParsimony.BinaryTree V) (w : Fin b → ℕ) (A : V → Bits b) :
    (∑ e ∈ Edges T, CubeLength w (A (ends e).1) (A (ends e).2)) =
    ∑ i, w i * BitsCost T (fun v => A v i) := by
  simp only [BitsCost,bits_boundary,CubeLength,card_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  by_cases h : A (ends e).1 i = A (ends e).2 i <;> simp [h]

theorem link_flip (E : Net b) (x y : Bits b)
    (h : ReflTransGen (Link E) x y) : ReflTransGen (Link E) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.head (Or.symm h) ih

theorem spans_tree (T : LongEdgeParsimony.BinaryTree V) (D A : V → Bits b)
    (ha : Fits T D A) (E : Sym2 V → Net b)
    (hp : ∀ e, ReflTransGen (Link (E e)) (A (ends e).1) (A (ends e).2))
    (x y : V) (hx : x ∈ Leaves T) (hy : y ∈ Leaves T) :
    ReflTransGen (Link ((Edges T).biUnion E)) (Project univ (D x)) (Project univ (D y)) := by
  have vertex (v : V) (h : v ∈ Leaves T) : Project univ (D v) = A v := by
    funext i
    simp [Project,ha v h]
  have edge (u v : V) (h : T.graph.Adj u v) :
      ReflTransGen (Link ((Edges T).biUnion E)) (A u) (A v) := by
    have hm : s(u,v) ∈ Edges T := by simpa [Edges]
    apply links_mono (show E s(u,v) ⊆ _ from subset_biUnion_of_mem E hm)
    have he := hp s(u,v)
    rcases Sym2.eq_iff.mp (ends_pair s(u,v)) with h|h
    · rwa [h.1,h.2] at he
    rw [h.1,h.2] at he
    exact link_flip _ _ _ he
  rw [vertex _ hx,vertex _ hy]
  have hw := (SimpleGraph.reachable_iff_reflTransGen x y).mp
    (T.isTree.connected.preconnected x y)
  clear hy
  induction hw with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (edge _ _ h)

/-- Weighted Buneman pruning for distinct binary split profiles. -/
theorem weighted_pruning {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (w : Fin b → ℕ) :
    SteinerMinimum D T w Finset.univ ≤
      ∑ i, w i * Minimum (BitsCost T) T (fun v => D v i) := by
  obtain ⟨A,ha,hc,he⟩ := eligible_minima T D
  choose E hE hp hw using (fun e : Sym2 V => eligible_path T D hDistinct w
    (A (ends e).1) (A (ends e).2) (he _) (he _))
  have hs : SteinerWitness D T univ ((Edges T).biUnion E) := by
    constructor
    · intro f hf
      obtain ⟨e,_,hf⟩ := mem_biUnion.mp hf
      exact hE e f hf
    intro x hx y hy
    exact spans_tree T D A ha E hp x y hx hy
  apply le_trans (min_le hs)
  apply le_trans (mass_bound w _ _)
  apply le_trans (sum_le_sum fun e _ => hw e)
  rw [weighted_sum]
  simp_rw [hc]
  exact le_rfl

end LongEdgeParsimonyProof
