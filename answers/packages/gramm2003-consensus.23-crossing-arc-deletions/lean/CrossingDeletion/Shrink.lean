module
public import CrossingDeletion.Network
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}

theorem shrink (G : Net V L) (S U A T : Finset V) (F : Finset (V → L)) (k : ℕ)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (small : ∀ g ∈ F, (G.exceptional U g).card ≤ k)
    (answers : ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ g ∈ F, G.fits U g ∧ G.sameKey U A f g) :
    (G.rareSet U F).card ≤ F.card*k ∧
    ∀ f, G.fits S f → (G.exceptional S f).card ≤ k →
      ∃ h, G.fits S h ∧ G.sameKey S T f h ∧ G.exceptional U h ⊆ G.rareSet U F := by
  constructor
  · exact card_biUnion_le.trans (by simpa using sum_le_sum small)
  intro f hf h
  obtain ⟨g,hg,hg',he⟩ := answers f hf h
  obtain ⟨sol,key⟩ := patch_key G S U A T f g border keep hf hg' he
  refine ⟨_,sol,key,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨a,by simpa [patch,a] using b⟩⟩

omit [DecidableEq V] in
theorem connected.touch (h : G.connected S) (ha : A ⊆ S) (hne : A.Nonempty)
    (out : ∃ y ∈ S, y ∉ A) : ∃ x ∈ A, ∃ y ∈ S, y ∉ A ∧ G.adj x y := by
  by_contra! neg
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,e⟩ := out
  exact e (h (fun z => z ∈ A) ⟨x,ha hx,hx⟩ (fun z _ w hw f hz => by
    by_contra ne
    exact neg z hz w hw ne f) y hy)

theorem reaches_mark (h : G.connected S) (hb : B.Nonempty) (sub : B ⊆ S)
    (ha : G.block (S \ B) A) : ∃ x ∈ A, x ∈ G.outside S B := by
  obtain ⟨z,hz⟩ := hb
  have a := Subset.trans ha.1 sdiff_subset
  obtain ⟨x,hx,y,hy,ny,he⟩ := h.touch a ha.2.1
    ⟨z,sub hz,fun m => (mem_sdiff.mp (ha.1 m)).2 hz⟩
  have b : y ∈ B := by
    by_contra b
    exact ny (ha.2.2.2 _ hx y (mem_sdiff.mpr ⟨hy,b⟩) he)
  exact ⟨x,hx,mem_filter.mpr ⟨a hx,y,b,G.sym he⟩⟩

theorem outside_bound (S B : Finset V) (d : ℕ)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d) :
    (G.outside S B).card ≤ B.card*d := by
  have sub : G.outside S B ⊆ B.biUnion (fun x => S.filter (G.adj x)) := by
    intro y e
    obtain ⟨a,x,hx,he⟩ := mem_filter.mp e
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨a,he⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simpa using sum_le_sum hd))

theorem blocks_bound (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (d : ℕ)
    (h : G.connected S) (sub : B ⊆ S)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U) :
    parts.card ≤ 1+B.card*d := by
  by_cases a : B.Nonempty
  · have touch (A : ↥parts) := reaches_mark h a sub (hp _ A.property)
    choose f hf using touch
    have c : parts.attach.card ≤ (G.outside S B).card := by
      apply card_le_card_of_injOn f
      · exact fun _ _ => (hf _).2
      intro i _ j _ e
      exact Subtype.ext (sep _ i.property _ j.property _ (hf i).1 (e.symm ▸ (hf j).1))
    rw [card_attach] at c
    exact (c.trans (outside_bound _ _ _ hd)).trans (Nat.le_add_left _ _)
  rw [not_nonempty_iff_eq_empty.mp a,sdiff_empty] at hp
  have full (A) (e : A ∈ parts) : A = S := by
    obtain ⟨hs,⟨x,hx⟩,_,cl⟩ := hp _ e
    exact Subset.antisymm hs (fun y hy =>
      h (fun z => z ∈ A) ⟨x,hs hx,hx⟩ (fun i _ j hj adj hi => cl i hi j hj adj) y hy)
  exact (card_le_one.mpr fun i hi j hj => (full i hi).trans (full j hj).symm).trans
    (Nat.le_add_right _ _)

end Net
end CrossingDeletion
