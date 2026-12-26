module
public import NetworkLedger.Model
import all NetworkLedger.Model
public noncomputable section

namespace NetworkLedger

open Finset
open scoped BigOperators

theorem cross_blob_cut_is_bridge {Taxon : Type*} [DecidableEq Taxon]
    (coverage side left right : Finset Taxon)
    (partition : left ∪ right = coverage) (_separate : Disjoint left right)
    (nontrivial : Nontrivial coverage side)
    (leftUncut : DoesNotCut coverage side left) (rightUncut : DoesNotCut coverage side right) :
    side = left ∨ side = right := by
  obtain ⟨hsub, hcard, hcomp⟩ := nontrivial
  have identify (a b : Finset Taxon) (cover : a ∪ b = coverage)
      (ha : a ⊆ side) (hb : b ⊆ coverage \ side) : side = a := by
    refine Subset.antisymm (fun x hx => ?_) ha
    have hmem : x ∈ a ∪ b := cover ▸ hsub hx
    rcases mem_union.mp hmem with hm | hm
    · exact hm
    · exact ((mem_sdiff.mp (hb hm)).2 hx).elim
  rcases leftUncut with hl | hl <;> rcases rightUncut with hr | hr
  · have hcov : coverage ⊆ side := partition ▸ union_subset hl hr
    have hz : coverage \ side = ∅ := sdiff_eq_empty_iff_subset.mpr hcov
    rw [hz, card_empty] at hcomp
    omega
  · exact Or.inl (identify left right partition hl hr)
  · exact Or.inr (identify right left (by simpa [union_comm] using partition) hr hl)
  · have hcov : coverage ⊆ coverage \ side := by
      intro x hx
      have hmem : x ∈ left ∪ right := partition ▸ hx
      exact (mem_union.mp hmem).elim (fun h => hl h) (fun h => hr h)
    have hz : side = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_sdiff.mp (hcov (hsub hx))).2 hx
    rw [hz, card_empty] at hcard
    omega

theorem optional_vocabularies_disjoint {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (fixed : Finset Split) (localSplits : (b : Blob) → State b → Finset Split)
    (outside : ∀ b state, Disjoint fixed (localSplits b state))
    (bridge : ∀ b c (sb : State b) (sc : State c), b ≠ c →
      ∀ s ∈ localSplits b sb, s ∈ localSplits c sc → s ∈ fixed) :
    Pairwise (fun b c => Disjoint (optionalVocabulary localSplits b)
      (optionalVocabulary localSplits c)) := by
  intro b c hbc
  rw [Finset.disjoint_left]
  intro s hb hc
  obtain ⟨sb, _, hsb⟩ := mem_biUnion.mp hb
  obtain ⟨sc, _, hsc⟩ := mem_biUnion.mp hc
  exact Finset.disjoint_left.mp (outside b sb) (bridge b c sb sc hbc s hsb hsc) hsb

theorem occupancy_zero {Blob : Type*} [Fintype Blob]
    {State : Blob → Type*} (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (state : (b : Blob) → State b) :
    totalOccupancy fixed localCount state = 0 ↔
      fixed = 0 ∧ ∀ b, localCount b (state b) = 0 := by
  simp [totalOccupancy]

theorem unique_iff_other_blobs_absent {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (state : (b : Blob) → State b) (owner : Blob)
    (witness : 0 < localCount owner (state owner)) :
    totalOccupancy fixed localCount state = 1 ↔
      fixed + localCount owner (state owner) = 1 ∧
        ∀ b, b ≠ owner → localCount b (state b) = 0 := by
  let f : Blob → ℕ := fun b => localCount b (state b)
  have hsplit := sum_erase_add (s := (univ : Finset Blob)) f (mem_univ owner)
  have hzero : (∑ b ∈ univ.erase owner, f b) = 0 ↔ ∀ b, b ≠ owner → f b = 0 := by
    simp
  change fixed + (∑ b, f b) = 1 ↔ fixed + f owner = 1 ∧ ∀ b, b ≠ owner → f b = 0
  rw [← hzero, ← hsplit]
  change 0 < f owner at witness
  omega

theorem occupancy_pgf_product {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (weight : (b : Blob) → State b → ℚ) (z : ℚ) :
    occupancyPgf (totalOccupancy fixed localCount) (productLaw weight) z =
      z ^ fixed * ∏ b, occupancyPgf (localCount b) (weight b) z := by
  unfold occupancyPgf totalOccupancy productLaw
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro state _
  rw [pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem rf_local_sum {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} (gene fixed : Finset Split)
    (localSplits : (b : Blob) → State b → Finset Split)
    (state : (b : Blob) → State b)
    (outside : ∀ b, Disjoint fixed (localSplits b (state b)))
    (distinct : Pairwise (fun b c => Disjoint (localSplits b (state b))
      (localSplits c (state c)))) :
    rf (displayed fixed localSplits state) gene =
      (gene.card : ℤ) + signedScore gene fixed + ∑ b, signedScore gene (localSplits b (state b)) := by
  let value : Split → ℤ := fun s => if s ∈ gene then -1 else 1
  have hscore (d : Finset Split) : rf d gene = (gene.card : ℤ) + signedScore gene d := by
    have hc := card_sdiff_add_card_inter gene d
    unfold rf signedScore
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [inter_comm d gene]
    omega
  rw [hscore]
  unfold displayed signedScore
  change (gene.card : ℤ) + (∑ s ∈ fixed ∪ univ.biUnion (fun b => localSplits b (state b)),
    value s) = _
  have hdis : Disjoint fixed (univ.biUnion (fun b => localSplits b (state b))) := by
    rw [Finset.disjoint_left]
    intro s hs hb
    obtain ⟨b, _, hsb⟩ := mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (outside b) hs hsb
  rw [Finset.sum_union hdis, Finset.sum_biUnion]
  · ring
  · exact fun b _ c _ h => distinct h

theorem exact_display_iff_local_matches {Blob Split : Type*}
    [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (gene fixed : Finset Split) (localSplits : (b : Blob) → State b → Finset Split)
    (state : (b : Blob) → State b)
    (outside : ∀ b, Disjoint fixed (optionalVocabulary localSplits b))
    (distinct : Pairwise (fun b c => Disjoint (optionalVocabulary localSplits b)
      (optionalVocabulary localSplits c)))
    (hf : fixed ⊆ gene) (vs : gene ⊆ fixed ∪ univ.biUnion (optionalVocabulary localSplits)) :
    displayed fixed localSplits state = gene ↔
      ∀ b, localSplits b (state b) = gene ∩ optionalVocabulary localSplits b := by
  have sub (b : Blob) : localSplits b (state b) ⊆ optionalVocabulary localSplits b :=
    fun s hs => mem_biUnion.mpr ⟨state b, mem_univ _, hs⟩
  have memDisplay (s : Split) :
      s ∈ displayed fixed localSplits state ↔
        s ∈ fixed ∨ ∃ b, s ∈ localSplits b (state b) := by
    simp [displayed]
  constructor
  · intro heq b
    apply Subset.antisymm
    · intro s hs
      exact mem_inter.mpr ⟨heq ▸ (memDisplay s).2 (Or.inr ⟨b, hs⟩), sub b hs⟩
    · intro s hs
      obtain ⟨hg, hb⟩ := mem_inter.mp hs
      rcases (memDisplay s).1 (heq.symm ▸ hg) with hf' | ⟨c,hc⟩
      · exact (Finset.disjoint_left.mp (outside b) hf' hb).elim
      · by_cases hc' : c = b
        · subst c
          exact hc
        · exact (Finset.disjoint_left.mp (distinct hc') (sub c hc) hb).elim
  · intro h
    ext s
    rw [memDisplay]
    constructor
    · intro hs
      rcases hs with hf' | ⟨b, hb⟩
      · exact hf hf'
      · rw [h b] at hb
        exact (mem_inter.mp hb).1
    · intro hs
      rcases mem_union.mp (vs hs) with hf' | hv
      · exact Or.inl hf'
      · obtain ⟨b, _, hb⟩ := mem_biUnion.mp hv
        exact Or.inr ⟨b, (h b).symm ▸ mem_inter.mpr ⟨hs, hb⟩⟩

theorem product_probability_local_matches {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (allowed : (b : Blob) → Finset (State b)) (weight : (b : Blob) → State b → ℚ) :
    (∑ state ∈ univ.pi allowed, ∏ b : Blob, weight b (state b (mem_univ b))) =
      ∏ b, ∑ s ∈ allowed b, weight b s := by
  simpa only [Finset.prod_attach_univ] using (Finset.prod_sum univ allowed weight).symm

theorem two_gall_multiplicity (z : ℚ) :
    (1 / 4 : ℚ) * (z ^ 2 + z ^ 3 + z ^ 3 + z ^ 4) =
      z ^ 2 * ((1 + z) / 2) ^ 2 := by
  ring

end NetworkLedger
