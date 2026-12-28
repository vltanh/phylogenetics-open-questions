module

public import ExplicitCover.NetworkCases
public import ExplicitCover.PathLower

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

open Stars

/-- `lem:subdivision` Pair requests on a graph with each edge subdivided twice. -/
theorem Proof.subdivided (n : ℕ) (E : List Pick) (h : ValidGraph (range n) E) :
    (Stars.blocks n n).labels.Nodup ∧
      ∀ A ∈ Stars.edges E, Target (Stars.blocks n n) A ∧ A.card = 2 := by
  exact ⟨blocks_wf n n,fun A a => edge_size h a⟩

lemma wins_member {T : Tree} {A : Finset ℕ} {S : List Pick} {x : ℕ}
    (r : T.reduce S = .tip x) (h : Covers T S A true) : x ∈ A := by
  obtain ⟨U,y,t,s,z⟩ := h
  have m := final_mem s
  rw [exact_leaves t] at m
  obtain rfl := Tree.tip.inj (r.symm.trans (z rfl))
  exact (mem_inter.mp m).2

lemma survivors {T : Tree} {F : Finset (Finset ℕ)} {k : ℕ}
    (c : Requests T F id (fun _ => true) k) :
    ∃ W : Finset ℕ, W.card ≤ k ∧ ∀ A ∈ F, ∃ x ∈ W, x ∈ A := by
  obtain ⟨C,b,r,d⟩ := c
  choose! win good using fun S m => (r S m).2
  refine ⟨C.toFinset.image win,card_image_le.trans (C.toFinset_card_le.trans b),fun A a => ?_⟩
  obtain ⟨S,j,u⟩ := d A a
  exact ⟨_,mem_image_of_mem win (List.mem_toFinset.mpr j),wins_member (good _ j) u⟩

/-- `thm:survivalpairs` The optimum for the subdivision is the vertex cover number
plus the original edge count. -/
theorem Proof.survival_pairs (n k : ℕ) (E : List Pick) (h : ValidGraph (range n) E) :
    Requests (Stars.blocks n n) (Stars.edges E) id (fun _ => true) (k + E.length) ↔
      Stars.VertexCover (range n) E k := by
  refine ⟨fun m => ?_,upper h⟩
  obtain ⟨W,b,a⟩ := survivors m
  refine remove_pins h W b (fun e he => ?_)
  have hits (x y) (j : ({x,y} : Finset ℕ) ∈ path e.1 e.2) : x ∈ W ∨ y ∈ W := by
    obtain ⟨u,w,z⟩ := a _ (mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,j⟩)
    rw [mem_insert,mem_singleton] at z
    rcases z with rfl|rfl <;> tauto
  exact ⟨hits _ _ (by simp [path]),hits _ _ (by simp [path]),hits _ _ (by simp [path])⟩

end ExplicitCover
