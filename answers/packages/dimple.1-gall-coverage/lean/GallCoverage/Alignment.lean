module

public import GallCoverage.SideDefs
public import GallCoverage.Orbits
public import GallCoverage.Cosets
public import GallCoverage.Arms

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma bool_concordance (x y z : Bool) (same : x = y ↔ x = z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- `lem:wings` -/
theorem align_wings {X S G : Type*} [Group G] [MulAction G S]
    (M : Finset X) (f t : X → S) (test : wingTest G M f t)
    (singles : ∀ x ∈ M, ∃ g : G, g • f x = t x) :
    ∃ g : G, aligns f t M g := by
  obtain ⟨wing,stable,dist,observed⟩ := test
  by_cases emp : M = ∅
  · exact ⟨1,by simp [aligns,emp]⟩
  obtain ⟨x,bx⟩ := ne_empty_iff_nonempty.mp emp
  obtain ⟨g,hg⟩ := singles x bx
  refine ⟨g,?_⟩
  intro y by'
  obtain ⟨h,hh⟩ := singles y by'
  have eq := (stable g x bx y by').trans (observed x bx y by')
  rw [hg,←hh] at eq
  exact (dist y by' g h (bool_concordance _ _ _ eq)).trans hh

/-- `thm:sides` -/
theorem side_alignment {X S R G V : Type*} [DecidableEq X] [Group G] [Fintype G]
    [MulAction G S] (D : BinaryAction G V)
    (taxa A M : Finset X) (inside : A ⊆ taxa) (ord : M ⊆ taxa)
    (k : ℕ) (o : OrbitData D k A.card) (bound : A.card ≤ k)
    (left right : Finset X → R) (equal : ∀ Y ⊆ taxa, Y.card ≤ k+1 → left Y = right Y)
    (f t : X → S)
    (expose : ∀ B ⊆ M, B.Nonempty → left (A ∪ B) = right (A ∪ B) → ∃ g : G, aligns f t B g)
    (wings : A.card = k → mass o.splits Fan.sources = 1 → wingTest G M f t) :
    ∃ g : G, aligns f t M g := by
  have localMatch (B : Finset X) (sub : B ⊆ M) (size : B.card ≤ k-A.card+1) :
      ∃ g : G, aligns f t B g := by
    by_cases e : B = ∅
    · exact ⟨1,by simp [aligns,e]⟩
    refine expose B sub (ne_empty_iff_nonempty.mp e)
      (equal _ (union_subset inside (sub.trans ord)) ?_)
    exact (card_union_le ..).trans (by omega)
  rcases generator_symmetry D k A.card o with small|⟨eq,entry,_⟩
  · exact align_all f t M _ small localMatch
  · refine align_wings M f t (wings eq entry) ?_
    intro x hx
    obtain ⟨g,hg⟩ := localMatch {x} (singleton_subset_iff.mpr hx) (by simp)
    exact ⟨g,hg x (mem_singleton_self _)⟩

/-- `lem:words` -/
theorem ordered_sides {X S G : Type*} [DecidableEq X] [Group G] [MulAction G S]
    (M : Finset X) (left right : SideWords M S)
    (g : G) (aligned : aligns left.position right.position M g)
    (orders : ∀ i j, ∀ x ∈ left.word i, ∀ y ∈ left.word i,
      x ∈ right.word j → y ∈ right.word j → x ≠ y →
        ∃ Y : Finset X, x ∈ Y ∧ y ∈ Y ∧ chosen Y (left.word i) = chosen Y (right.word j)) :
    ∀ i, left.word i = right.word (g • i) := by
  intro i
  have same (x) : x ∈ left.word i ↔ x ∈ right.word (g • i) := by
    rw [left.incidence,right.incidence]
    constructor
    · rintro ⟨hx,e⟩
      exact ⟨hx,(aligned x hx).symm.trans (congrArg (g • ·) e)⟩
    · rintro ⟨hx,e⟩
      refine ⟨hx,?_⟩
      have h := congrArg (g⁻¹ • ·) ((aligned x hx).trans e)
      simpa only [inv_smul_smul] using h
  refine list_from_pairs _ _ (left.simple _) (right.simple _) same ?_
  intro x hx y hy ne
  exact orders i _ x hx y ((same y).mpr hy) ((same x).mp hx) hy ne

end GallCoverageProof
