module

public import GallCoverage.Alignment
public import GallCoverage.Ideal

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `thm:bounded` -/
theorem small_certificates {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (family : Finset (Finset X)) (proj : hereditary record) (d : ℕ)
    (localWidth : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ d ∧ record a A ≠ record b A) :
    identifies top aux record family ↔
      ∀ a b, aux a = aux b → top a ≠ top b →
        ∃ A, A.card ≤ d ∧ witness record a b A ∧ ∃ Y ∈ family, A ⊆ Y := by
  rw [ideal_criterion top aux record family proj]
  constructor
  · intro h a b eq ne
    obtain ⟨A,w,hit⟩ := h a b eq ne
    obtain ⟨B,sub,bound,diff⟩ := localWidth a b A w.1
    have same : B = A := by_contradiction fun bad =>
      diff (w.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,bad⟩))
    exact ⟨A,by rwa [←same],w,hit⟩
  · intro h a b eq ne
    obtain ⟨A,_,w,hit⟩ := h a b eq ne
    exact ⟨A,w,hit⟩

/-- `thm:threshold` -/
theorem uniform_order {X W N G R : Type*}
    (top : W → N) (aux : W → G) (record : W → Finset X → R)
    (taxa : Finset X) (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (proj : hereditary record) (d : ℕ) (le : d ≤ taxa.card)
    (full : ∀ a b, aux a = aux b → top a ≠ top b → record a taxa ≠ record b taxa)
    (upper : ∀ a b, aux a = aux b → top a ≠ top b →
      ∀ A ⊆ taxa, witness record a b A → A.card ≤ d)
    (lift : ∀ A ⊆ taxa, A.card = d →
      ∃ a b, aux a = aux b ∧ top a ≠ top b ∧
        ∀ Y ⊆ taxa, ¬ A ⊆ Y → record a Y = record b Y) :
    identifies top aux record family ↔ covers taxa family d := by
  constructor
  · intro h A sa ca
    obtain ⟨a,b,eq,ne,mask⟩ := lift A sa ca
    by_contra! miss
    exact ne (h a b eq (fun Y hy => mask Y (inside Y hy) (miss Y hy)))
  · intro cover
    refine width_transfer top aux record taxa family d proj ?_ (by rwa [min_eq_left le])
    intro a b eq ne
    obtain ⟨A,sa,w⟩ := minimal_witness record a b taxa (full a b eq ne)
    exact ⟨A,sa,upper a b eq ne A sa w,w.1⟩

/-- `thm:worddeck` -/
theorem bounded_word_deck {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k+1 → left Y = right Y)
    (a b : SideWords M S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) →
      ∃ g : G, aligns a.position b.position B g)
    (wings : A.card = k → mass o.splits Fan.sources = 1 → wingTest G M a.position b.position)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∃ g : G, ∀ i, a.word i = b.word (g • i) := by
  obtain ⟨g,h⟩ := side_alignment D taxa A M inside ord k o bound left right equal
    a.position b.position expose wings
  exact ⟨g,ordered_sides M a b g h orders⟩

end GallCoverageProof
