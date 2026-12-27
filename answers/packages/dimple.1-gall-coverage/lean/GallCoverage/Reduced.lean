module

public import GallCoverage.Motion
public import GallCoverage.Deck
public import GallCoverage.Marked

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `thm:reduced` -/
theorem reduced_word_deck {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (critical : M.card = k-A.card+1)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k → left Y = right Y)
    (a b : SideWords M S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) →
      ∃ g : G, aligns a.position b.position B g)
    (m : Motion G S (mass o.splits Fan.sources) (mass o.joins Fan.turn))
    (wings : k-A.card = 1 → (∀ x ∈ M, doubleOrbit G (a.position x)) →
      wingTest G M a.position b.position)
    (terminal : A.card = k → ∀ x ∈ M, ∃ g : G, g • a.position x = b.position x)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∃ g : G, ∀ i, a.word i = b.word (g • i) := by
  suffices ∃ g : G, aligns a.position b.position M g by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,ordered_sides M a b g hg orders⟩
  rcases bound.eq_or_lt with eq | lt
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show M.card = 1 by omega)
    obtain ⟨g,hg⟩ := terminal eq x (by simp [hx])
    exact ⟨g,by simp [aligns,hx,hg]⟩
  refine extra_alignment D k A.card o a.position b.position M critical lt ?_ m wings
  intro B sub
  by_cases e : B = ∅
  · exact ⟨1,by simp [aligns,e]⟩
  have size := card_lt_card sub
  refine expose B sub.1 (ne_empty_iff_nonempty.mp e)
    (equal _ (union_subset inside (sub.1.trans ord)) ?_)
  exact (card_union_le ..).trans (by omega)

/-- `thm:reduced` -/
theorem sharper_certificates {X W R : Type*}
    (record : W → Finset X → R) (k : ℕ)
    (bounded : ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 3 (k+1) ∧ record a A ≠ record b A)
    (critical : ∀ a b A, 5 ≤ A.card → A.card = k+1 →
      (∀ B ⊂ A, record a B = record b B) → record a A = record b A) :
    ∀ a b Y, record a Y ≠ record b Y →
      ∃ A ⊆ Y, A.card ≤ max 4 k ∧ record a A ≠ record b A := by
  intro a b Y ne
  obtain ⟨B,sB,cb,d⟩ := bounded a b Y ne
  obtain ⟨A,sA,w⟩ := minimal_witness record a b B d
  refine ⟨A,sA.trans sB,?_,w.1⟩
  have bound := card_le_card sA
  by_contra! large
  exact w.1 (critical a b A (by omega) (by omega) w.2)

/-- `lem:words` -/
theorem anchor_orders {X S G : Type*} [DecidableEq X] [Group G] [MulAction G S]
    (ordinary free : Finset X) (a b : SideWords ordinary S)
    (g : G) (align : aligns a.position b.position free g)
    (fixed : ∀ x ∈ ordinary, x ∉ free → g • a.position x = b.position x)
    (orders : ∀ i j, ∀ x ∈ a.word i, ∀ y ∈ a.word i,
      x ∈ b.word j → y ∈ b.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (a.word i) = chosen Y (b.word j)) :
    ∀ i, a.word i = b.word (g • i) := by
  refine ordered_sides ordinary a b g ?_ orders
  intro x hx
  by_cases mem : x ∈ free
  · exact align x mem
  · exact fixed x hx mem

/-- `lem:extend` -/
theorem extend_smaller_deck {X W R : Type*}
    (record : W → Finset X → R) (taxa : Finset X) (family : Finset (Finset X))
    (proj : hereditary record) (d k : ℕ) (le : d ≤ taxa.card) (cover : covers taxa family d)
    (extend : ∀ u v Y, Y ⊆ taxa → Y.card ≤ k →
      (∀ A ⊆ Y, A.card ≤ d → record u A = record v A) → record u Y = record v Y)
    (u v : W) (eq : ∀ Y ∈ family, record u Y = record v Y) :
    ∀ Y ⊆ taxa, Y.card ≤ k → record u Y = record v Y := by
  intro Y sy card
  refine extend u v Y sy card ?_
  intro A sa ca
  obtain ⟨B,ab,sb,cb⟩ := exists_subsuperset_card_eq (sa.trans sy) ca le
  obtain ⟨Z,hz,bz⟩ := cover B sb cb
  exact proj u v _ _ (ab.trans bz) (eq Z hz)

end GallCoverageProof
