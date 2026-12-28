import HierarchyChildren
import HierarchyVariance

namespace ConditionalColless.Grafting
open Finset Subsets

noncomputable def childrenOf (H : Finset (Finset ℕ)) (V : Finset ℕ) := by
  classical exact H.filter fun A=>Child H A V

@[simp] theorem mem_childrenOf {H : Finset (Finset ℕ)} {A V : Finset ℕ} :
    A∈childrenOf H V ↔ Child H A V := by
  classical
  exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨h.1,h⟩⟩

private def blockConstant (b : Block) := b.children.card≤2 ∨
  (b.children.card=3 ∧ ∃ t,∀ i∈b.children,b.weight i=t)

def constantAt (w : ℕ→ℕ) (C : Finset (Finset ℕ)) := C.card≤2 ∨
  (C.card=3 ∧ ∃ t,∀ A∈C,(∑ i∈A,w i)=t)

private theorem constant_matches {D w v b} (m:Matches D w v b) : blockConstant b ↔ constantAt w v.children := by
  have num : b.children.card=v.children.card := by
    rw [m.representatives,card_image_of_injOn (fun A ha C hc e=>m.distinct A ha C hc e)]
  have same (t:ℕ) : (∀ i∈b.children,b.weight i=t) ↔ ∀ A∈v.children,(∑ i∈A,w i)=t := by
    constructor
    · intro f A am;rw [←m.weights _ am]
      exact f _ (m.representatives ▸ mem_image_of_mem _ am)
    · intro f i im;rw [m.representatives] at im
      obtain ⟨A,am,rfl⟩:=mem_image.mp im;rw [m.weights _ am];exact f _ am
  simp only [blockConstant,constantAt,num];exact or_congr Iff.rfl (and_congr Iff.rfl (exists_congr same))

private theorem all_constant {D w vs bs} (m:List.Forall₂ (Matches D w) vs bs) :
    (∀ b∈bs,blockConstant b) ↔ ∀ v∈vs,constantAt w v.children := by
  induction m with
  | nil => simp
  | cons h _ ih => simpa only [List.forall_mem_cons] using and_congr (constant_matches h) ih

private theorem small_blocks {D K} (p:Plan D K) (d:D.card≤1) (w : ℕ→ℕ) :
    ∀ b∈p.blocks w,blockConstant b := by
  cases p with
  | star X _ =>
    intro b h;rcases List.mem_singleton.mp h with rfl
    exact Or.inl (le_trans d (by decide))
  | @grow D₀ _ _ s a _ many _ =>
    have inc : s.taxa⊆s.expand D₀ := by rw [Site.expand,if_pos a];exact subset_union_right
    have bound := card_le_card inc
    omega

/-- The zero-variance classification on the actual hierarchy, specified solely
by the direct inclusion children in the input clade family. Every input
taxon has positive weight. The singleton sample is included. -/
theorem immediate_variance_zero (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty)
    (comp:Compatible K) (w : ℕ→ℕ) (pos:∀ i∈D,0<w i) :
    let H:=family (essential K D) D
    globalVariance K D ne w=0 ↔ ∀ V∈H, 2≤V.card → constantAt w (childrenOf H V) := by
  let p:=resolutionPlan K D ne comp
  let H:=family (essential K D) D
  rw [compatible_variance_zero K D ne comp w pos]
  change (∀ b∈p.blocks w,blockConstant b) ↔ ∀ V∈H,2≤V.card → constantAt w (childrenOf H V)
  by_cases large:2≤D.card
  · rw [all_constant (p.blocks_match_children w)]
    have cs (v : Vertex) (vm:v∈p.vertices) : v.children=childrenOf H v.parent := by
      ext C;exact (p.children_exact large vm C).trans mem_childrenOf.symm
    constructor
    · intro byVertex V vh many
      have root : V∈insert D (essential K D) := by
        rcases mem_insert.mp vh with rfl|m
        · exact mem_insert_self ..
        rcases mem_union.mp m with m|m
        · exact mem_insert_of_mem m
        obtain ⟨_,_,rfl⟩:=mem_image.mp m;simp at many
      obtain ⟨v,vm,rfl⟩:=List.mem_map.mp ((p.parents V).mpr root)
      rw [←cs v vm];exact byVertex v vm
    · intro byClade v vm;rw [cs v vm];exact byClade _ (p.parent_in_family vm) (p.parent_large large vm)
  · constructor
    · intro _ V vm many
      have count:=card_le_card (p.family_sub vm)
      omega
    · intro _;exact small_blocks p (by omega) w

/-- For ordinary Colless, a vertex of degree at least three must have exactly
three immediate child clades and all three must have the same taxon count. -/
theorem ordinary_immediate_variance_zero (K : Finset (Finset ℕ)) (D : Finset ℕ) (ne:D.Nonempty)
    (comp:Compatible K) :
    let H:=family (essential K D) D
    globalVariance K D ne (fun _=>1)=0 ↔ ∀ V∈H,2≤V.card →
      (childrenOf H V).card≤2 ∨ ((childrenOf H V).card=3 ∧
        ∃ t, ∀ A∈childrenOf H V,A.card=t) := by
  simpa [constantAt] using immediate_variance_zero K D ne comp (fun _=>1) (by simp)

end ConditionalColless.Grafting
