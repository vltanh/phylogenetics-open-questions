module

public import EQSCherry.WeightedGeometry

@[expose] public section

namespace EQSCherry
open Finset
open scoped BigOperators
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Every true cherry has observed good support at most its local pollution bound. -/
theorem weightedGood_cherry_le {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ch : Cherry S x y) :
    weightedGood I w q x y ≤ pollution := by
  obtain ⟨V,hV,vx,vy⟩ := cherry_tripod hS hx hy ch
  apply le_trans _ (h.noise V hV)
  apply weightedMass_mono h.nonnegative
  intro i hi sep
  exact separated_badAt hV (h.valid i hi).1 (h.valid i hi).2 vx vy sep

/-- Every noncherry receives all correct witness mass between its incident vertices. -/
theorem weightedGood_noncherry_ge {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (notch : ¬Cherry S x y) :
    coverage ≤ weightedGood I w q x y := by
  obtain ⟨V,hV,vx⟩ := leaf_tripod hS hn hx
  obtain ⟨W,hW,wy⟩ := leaf_tripod hS hn hy
  have vw : V ≠ W := by
    intro eq
    exact notch (common_tripod_cherry hS hV ne vx (eq.symm ▸ wy))
  apply (h.paths V hV W hW vw).trans
  apply weightedMass_mono h.nonnegative
  intro i _ conn
  exact witness_separates hV hW vx wy conn

/-- Minimum observed support selects a true cherry under a strict geometric margin. -/
theorem minimumGood_cherry {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (minimum : MinimumGood U I w q x y) : Cherry S x y := by
  by_contra notch
  obtain ⟨a,ha,b,hb,ch⟩ := cherry_exists hS hn
  have low := weightedGood_noncherry_ge hS hn h hx hy ne notch
  have high := weightedGood_cherry_le hS h ha hb ch
  have compare := minimum a ha b hb ch.1
  linarith

/-- Finite minimum selection requires no knowledge of the generating tree or margin. -/
theorem minimumGood_exists {U : Finset α} (hn : 2 ≤ U.card)
    (I : Finset ι) (w : ι → ℝ) (q : ι → Quartet α) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ MinimumGood U I w q x y := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < U.card by omega)
  let P := (U ×ˢ U).filter fun p => p.1 ≠ p.2
  have nonempty : P.Nonempty :=
    ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,ab⟩⟩
  obtain ⟨p,hp,minimal⟩ := exists_min_image P
    (fun p => weightedGood I w q p.1 p.2) nonempty
  obtain ⟨pair,ne⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp pair
  refine ⟨p.1,hx,p.2,hy,ne,?_⟩
  intro x hx y hy xy
  exact minimal (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy⟩)

/-- Correctness for every minimum-support contraction order, including arbitrary ties. -/
theorem weighted_decoder_correct {U : Finset α} {S R : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (h : WeightedMargin U S I w q coverage pollution)
    (gap : pollution < coverage) (run : WeightedDecodes w U I q R) : R=S := by
  induction run generalizing S with
  | stop U I q hn => exact (three_taxon_sides hS hn).symm
  | @step U I q R x y large hx hy ne minimum tail ih =>
    have ch := minimumGood_cherry hS (by omega) h gap hx hy ne minimum
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hm := weightedMargin_quotient (collapse x y) h
    rw [collapse_image hx hy ne] at hs hm
    have eq := ih hs hm
    rw [eq]
    exact expand_quotient hS hx hy ch

/-- The minimum-support decoder always reaches the three-leaf base under the margin. -/
theorem weighted_decoder_exists {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    ∃ R, WeightedDecodes w U I q R := by
  induction hncard : U.card using Nat.strong_induction_on generalizing U S I q with
  | ind n ih =>
    by_cases three : U.card=3
    · exact ⟨_,.stop U I q three⟩
    have large : 4 ≤ U.card := by omega
    obtain ⟨x,hx,y,hy,ne,minimum⟩ := minimumGood_exists (U := U) (by omega) I w q
    have ch := minimumGood_cherry hS hn h gap hx hy ne minimum
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hm := weightedMargin_quotient (collapse x y) h
    rw [collapse_image hx hy ne] at hs hm
    have size : (U.erase y).card+1=U.card := card_erase_add_one hy
    obtain ⟨R,run⟩ := ih (U.erase y).card (by omega) hs (by omega) hm rfl
    exact ⟨_,.step large hx hy ne minimum run⟩

/-- Exact reconstruction with local vertex contamination, for all numbers of taxa. -/
theorem weighted_reconstruct {U : Finset α} {S : Finset (Finset α)}
    {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (h : WeightedMargin U S I w q coverage pollution) (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  obtain ⟨R,run⟩ := weighted_decoder_exists hS hn h gap
  have eq := weighted_decoder_correct hS h gap run
  exact ⟨eq ▸ run,fun R run => weighted_decoder_correct hS h gap run⟩

/-- A clean covered subsystem plus arbitrary bounded total contamination satisfies
the stronger local geometric margin. Clean/error labels are proof witnesses only. -/
theorem contamination_margin {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution) :
    WeightedMargin U S I w q coverage pollution := by
  refine ⟨hw,valid,?_,?_⟩
  · intro V hV W hW ne
    exact (cover V hV W hW ne).trans (weightedMass_subset hw sub)
  · intro V hV
    have cleanZero : weightedMass C w (fun i => BadAt V (q i)) = 0 := by
      classical
      unfold weightedMass
      apply sum_eq_zero
      intro i hi
      simp [displayed_not_badAt hS hV (clean i hi)]
    have partition := weightedMass_partition w (fun i => BadAt V (q i)) sub
    rw [cleanZero,add_zero] at partition
    rw [← partition]
    apply le_trans _ budget
    apply weightedMass_mono
    · intro i hi; exact hw i (mem_sdiff.mp hi).1
    · intro i _ _; trivial

/-- Total contamination below the clean path coverage suffices for exact recovery. -/
theorem weighted_reconstruct_contaminated {U : Finset α} {S : Finset (Finset α)}
    {I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage pollution : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card) (hw : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (sub : C ⊆ I)
    (clean : ∀ i ∈ C, Displayed U S (q i))
    (cover : WeightedCover U S C w q coverage)
    (budget : weightedMass (I \ C) w (fun _ => True) ≤ pollution)
    (gap : pollution < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  exact weighted_reconstruct hS hn
    (contamination_margin hS hw valid sub clean cover budget) gap

/-- Deletion of total weight d reduces every correct path's mass by at most d. -/
theorem weightedCover_delete {U : Finset α} {S : Finset (Finset α)}
    {P C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted : ℝ}
    (hw : ∀ i ∈ P, 0 ≤ w i) (sub : C ⊆ P)
    (cover : WeightedCover U S P w q coverage)
    (budget : weightedMass (P \ C) w (fun _ => True) ≤ deleted) :
    WeightedCover U S C w q (coverage-deleted) := by
  intro V hV W hW ne
  have lower := cover V hV W hW ne
  have partition := weightedMass_partition w (fun i => Connects V W (q i)) sub
  have discarded : weightedMass (P \ C) w (fun i => Connects V W (q i)) ≤ deleted := by
    apply le_trans _ budget
    apply weightedMass_mono
    · intro i hi; exact hw i (mem_sdiff.mp hi).1
    · intro i _ _; trivial
  linarith

/-- Arbitrary deletions and insertions are allowed if their total budgets sum to
less than original path coverage. A substitution is one deletion plus one insertion. -/
theorem weighted_reconstruct_corrupted {U : Finset α} {S : Finset (Finset α)}
    {P I C : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage deleted inserted : ℝ}
    (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hwP : ∀ i ∈ P, 0 ≤ w i) (hwI : ∀ i ∈ I, 0 ≤ w i)
    (valid : WeightedValid U I q) (subP : C ⊆ P) (subI : C ⊆ I)
    (clean : ∀ i ∈ P, Displayed U S (q i))
    (cover : WeightedCover U S P w q coverage)
    (deletions : weightedMass (P \ C) w (fun _ => True) ≤ deleted)
    (insertions : weightedMass (I \ C) w (fun _ => True) ≤ inserted)
    (gap : deleted+inserted < coverage) :
    WeightedDecodes w U I q S ∧ ∀ R, WeightedDecodes w U I q R → R=S := by
  apply weighted_reconstruct_contaminated hS hn hwI valid subI
    (fun i hi => clean i (subP hi)) (weightedCover_delete hwP subP cover deletions) insertions
  linarith

end EQSCherry
