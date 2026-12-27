module

public import BlockCover.Sockets

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Shape

variable {B : Network} {X Y : Shape} {L : List Shape} {S : List Pair}

def block (L : List Shape) (S : List Pair) :=
  S.filter fun p => !(L.any fun X => portTest X.graph.leaves p)

def insideRows (L : List Shape) (S : List Pair) :=
  L.flatMap fun Q => Q.internalProjection S

def rest (X : Shape) (S : List Pair) :=
  S.filter fun p => !portTest X.graph.leaves p

lemma block_cons : block (X::L) S = block L (rest X S) := by
  simp only [block,rest,List.filter_filter,List.any_cons,Bool.not_or,Bool.and_comm]

lemma Sockets.unchanged (h : Sockets B (X::L)) (a : Y ∈ L) :
    Y.internalProjection (rest X S) = Y.internalProjection S := by
  unfold internalProjection rest
  rw [List.filter_filter]
  apply congrArg (fun f : Pair → Bool => S.filter f)
  funext p
  have d := (List.pairwise_cons.mp h.separate).1 Y a
  by_cases e : p.1 ∈ Y.graph.leaves
  · have n : p.1 ∉ X.graph.leaves := fun k =>
      disjoint_left.mp d (X.graph.leaf_nodes k) (Y.graph.leaf_nodes e)
    simp [portTest,n]
  simp [e]

lemma Sockets.actions (h : Sockets B L) (m : MinimalReduction (expand B L) S) :
    (∀ X ∈ L, MinimalReduction X.graph (X.internalProjection S)) ∧
    (∀ T : Network, T.Tree → (T.reduce (insideRows L S ++ block L S)).leaves =
      (T.reduce S).leaves) ∧
    ∃ σ : Perm, (∀ X ∈ L, σ X.root = representative S X) ∧
      (∀ a ∈ B.nodes, (∀ X ∈ L, a ≠ X.root) → σ a = a) ∧
      MinimalReduction (B.ren σ) (block L S) := by
  induction L generalizing B S with
  | nil =>
    refine ⟨by simp,by simp [insideRows,block],Equiv.refl _,by simp,by simp,?_⟩
    have e : B.ren (Equiv.refl ℕ) = B := by apply ren_ext <;> intros <;> rfl
    simpa [e,block] using (show MinimalReduction B S from m)
  | cons X L ih =>
    obtain ⟨i,o,k⟩ := h.first.strip h.tail.well.1 (h.clean X (by simp)) m
    let w := representative S X
    have a : w ∈ X.graph.nodes := X.graph.leaf_nodes (i.winner (h.clean X (by simp)))
    let τ := Equiv.swap X.root w
    have fixed (Y) (e : Y ∈ L) (v) (q : v ∈ Y.graph.nodes) : τ v = v :=
      let d := disjoint_right.mp ((List.pairwise_cons.mp h.separate).1 Y e) q
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (root_mem X.graph) d).symm
        (ne_of_mem_of_not_mem a d).symm
    have l : (expand B L).Link X.root (Network.tip w) :=
      h.first.bottom_sub (by rw [tip_nodes,singleton_subset_iff];exact a)
    have z : MinimalReduction (expand (B.ren τ) L) (rest X S) := by
      rw [← expand_rename τ fixed,← l.end_fill]
      exact o
    obtain ⟨r,f,σ,d,c,q⟩ := ih (h.swapped a) z
    refine ⟨?_,?_,τ.trans σ,?_,?_,?_⟩
    · intro Y e
      rcases List.mem_cons.mp e with rfl|e
      · exact i
      rw [← h.unchanged e]
      exact r _ e
    · intro T t
      have j : insideRows L S = insideRows L (rest X S) :=
        List.flatMap_congr (fun Y e => (h.unchanged e).symm)
      change (T.reduce ((X.internalProjection S ++ insideRows L S) ++ block (X::L) S)).leaves = _
      rw [List.append_assoc,j,block_cons,reduce_append,f _ (t.reduce _),← reduce_append]
      exact k _ t
    · intro Y e
      rw [Equiv.trans_apply]
      rcases List.mem_cons.mp e with rfl|e
      · have t := (ren_node τ).mpr (B.leaf_nodes (h.links Y (by simp)).hole)
        rw [show τ Y.root = w from Equiv.swap_apply_left _ _] at t ⊢
        apply c _ t
        intro U u
        exact ne_of_mem_of_not_mem a (disjoint_right.mp
          ((List.pairwise_cons.mp h.separate).1 U u) (root_mem U.graph))
      rw [fixed _ e Y.root (root_mem Y.graph),d Y e]
      unfold representative
      rw [h.unchanged e]
    · intro v u j
      have n := j X (by simp)
      have no := (h.links X (by simp)).above u n
      have e : τ v = v := Equiv.swap_apply_of_ne_of_ne n (ne_of_mem_of_not_mem a no).symm
      have t : v ∈ (B.ren τ).nodes := by simpa only [e] using (ren_node τ).mpr u
      rw [Equiv.trans_apply,e,c _ t (fun Y z => j Y (List.mem_cons_of_mem _ z))]
    · have eq : B.ren (τ.trans σ) = (B.ren τ).ren σ := by
        simp [ren,image_image]
        rfl
      rw [block_cons,eq]
      exact q

end Shape
end
end BlockCover
