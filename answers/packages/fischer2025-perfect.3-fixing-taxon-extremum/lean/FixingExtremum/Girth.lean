module

public import FixingExtremum.Base

@[expose] public section

/-! At codimension two the missing facets are complementary pairs.
    Stability is exactly the absence of a degree-one vertex. -/
namespace FixingExtremum

open Finset
variable {α : Type*} [DecidableEq α]

private theorem omit_one {S R : Finset α} (sub : R ⊆ S) (card : S.card = R.card + 1) :
    ∃ x ∈ S, x ∉ R ∧ R = S.erase x := by
  have h := Finset.card_sdiff_of_subset sub
  obtain ⟨x,eq⟩ := Finset.card_eq_one.mp (show (S \ R).card = 1 by omega)
  have xx := Finset.mem_sdiff.mp (eq.symm ▸ Finset.mem_singleton_self x : x ∈ S \ R)
  refine ⟨x,xx.1,xx.2,?_⟩
  ext y
  simp only [mem_erase]
  constructor
  · exact fun hy => ⟨fun r => xx.2 (r ▸ hy), sub hy⟩
  · rintro ⟨ne,hy⟩
    by_contra no
    exact ne (Finset.mem_singleton.mp (eq ▸ Finset.mem_sdiff.mpr ⟨hy,no⟩))

/-- The general simplex test: no (k+1)-set has exactly one missing k-facet. -/
theorem stable_iff_simplex_counts {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) :
    Stable U D ↔ ∀ S ⊆ U, S.card = k + 1 → (D.filter (· ⊆ S)).card ≠ 1 := by
  classical
  constructor
  · intro st S sU sz one
    obtain ⟨F,eq⟩ := Finset.card_eq_one.mp one
    have ⟨hF,fs⟩ := Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self F :
      F ∈ D.filter (· ⊆ S))
    obtain ⟨v,vs,vn,_⟩ := omit_one fs (by rw [(un F hF).2, sz])
    obtain ⟨x,hx,hr⟩ := st F hF v (sU vs) vn
    have member : insert v (F.erase x) ∈ D.filter (· ⊆ S) :=
      mem_filter.mpr ⟨hr, insert_subset vs ((erase_subset ..).trans fs)⟩
    have same := mem_singleton.mp (eq ▸ member)
    exact vn (same ▸ Finset.mem_insert_self ..)
  · intro no F hF v vu vn
    let S := insert v F
    have fs : F ⊆ S := Finset.subset_insert ..
    have sz : S.card = k+1 := by simp [S,vn,(un F hF).2]
    have sub : S ⊆ U := Finset.insert_subset vu (un F hF).1
    have fr : F ∈ D.filter (· ⊆ S) := mem_filter.mpr ⟨hF,fs⟩
    have another : ∃ G ∈ D.filter (· ⊆ S), G ≠ F := by
      by_contra! h
      apply no S sub sz
      apply Finset.card_eq_one.mpr
      exact ⟨F, Subset.antisymm (fun G hg => mem_singleton.mpr (h G hg))
        (Finset.singleton_subset_iff.mpr fr)⟩
    obtain ⟨G,hG,ne⟩ := another
    obtain ⟨gd,gs⟩ := mem_filter.mp hG
    obtain ⟨x,xs,_,eq⟩ := omit_one gs (by rw [sz,(un G gd).2])
    have xv : x ≠ v := by
      rintro rfl
      exact ne (by simpa [S,vn] using eq)
    have xf := (mem_insert.mp xs).resolve_left xv
    refine ⟨x,xf,?_⟩
    rw [show insert v (F.erase x) = G by simpa [S, Finset.erase_insert_of_ne xv.symm] using eq.symm]
    exact gd

/-- Edge set of the complement graph in codimension two. -/
def complementEdges (U : Finset α) (D : Finset (Finset α)) := D.image (U \ ·)

theorem complementEdges_uniform {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k+2) : Uniform 2 U (complementEdges U D) := by
  intro E hE
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset (un F hF).1, (un F hF).2, size]
  omega

/-- Graph degree equals the number of missing facets on the simplex U-u. -/
theorem degree_complementEdges {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) {u : α} (hu : u ∈ U) :
    ((complementEdges U D).filter (u ∈ ·)).card = (D.filter (· ⊆ U.erase u)).card := by
  rw [complementEdges, Finset.filter_image]
  have eq : (D.filter (fun F => u ∈ U \ F)) = D.filter (· ⊆ U.erase u) := by
    ext F
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hF,_,absent⟩
      exact ⟨hF, fun x hx => mem_erase.mpr ⟨fun r => absent (r ▸ hx), (un F hF).1 hx⟩⟩
    · rintro ⟨hF,sub⟩
      exact ⟨hF,hu, fun h => notMem_erase u U (sub h)⟩
  rw [eq]
  apply Finset.card_image_of_injOn
  intro R hr S hs same
  have uR := (un R (mem_filter.mp hr).1).1
  have uS := (un S (mem_filter.mp hs).1).1
  have back := congrArg (fun E : Finset α => U \ E) same
  simpa [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr uR, Finset.inter_eq_right.mpr uS]
    using back

/-- **Theorem 3.1** (`thm:small`), its degree part. At the first possible order, stability is
precisely the absence of a degree-one vertex of the graph whose edges are complementary pairs. -/
theorem stable_iff_complement_degrees {k : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (un : Uniform k U D) (size : U.card = k+2) :
    Stable U D ↔ ∀ u ∈ U, ((complementEdges U D).filter (u ∈ ·)).card ≠ 1 := by
  rw [stable_iff_simplex_counts un]
  constructor
  · intro test u hu
    rw [degree_complementEdges un hu]
    exact test _ (erase_subset ..) (by have := card_erase_add_one hu; omega)
  · intro deg S sub sz
    obtain ⟨u,hu,_,rfl⟩ := omit_one sub (by omega)
    rw [← degree_complementEdges un hu]
    exact deg u hu

end FixingExtremum
