module

public import Bicomb.BranchClassification

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

private theorem comb_two_leaves (i j : ℕ) (h : i ≠ j) :
    combLaw ({i} ∪ {j}) (fork {i} {j} {{i}} {{j}}) = 1 := by
  rw [comb_kernel (Binary.leaf i) (Binary.leaf j) (by simp [h]),Finset.card_singleton,
    Finset.card_singleton,GroupElimination.comb_single_pair,leaf_mass comb_probability,
    leaf_mass comb_probability,mul_one,mul_one]

theorem quartet_split (p : Law) (v : ℕ → ℕ → ℝ) (hv : HasChildren p combLaw v) :
    p quartetLabels balanced = v 2 2 := by
  have hl := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  have hr := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  have e := hv hl hr (by decide)
  rw [comb_two_leaves 0 1 (by decide),comb_two_leaves 2 3 (by decide),mul_one,mul_one] at e
  convert e using 2 <;> decide

theorem marked_witnesses :
    markedLaw quartetLabels balanced = 1 / 15 ∧ markedLaw fiveLabels giraffe = 0 := by
  constructor
  · rw [quartet_split _ _ marked_hasChildren,markedSplit,
      GroupElimination.comb_split_zero (by decide) (by decide)]
    norm_num [Nat.factorial]
  · exact (support_iff_giraffe_zero marked_probability marked_exchangeable marked_sampling).mp
      marked_support

theorem comb_not_balanced : combLaw quartetLabels balanced = 0 := by
  rw [quartet_split _ _ comb_kernel,GroupElimination.comb_split_zero (by decide) (by decide)]

theorem classical_balanced :
    pdaLaw quartetLabels balanced = 1 / 15 ∧ yuleLaw quartetLabels balanced = 1 / 9 := by
  have hy : ((balanced.filter fun u => 1 < u.card).prod fun u => (u.card-1 : ℕ)) = 3 := by decide
  norm_num [pdaLaw, yuleLaw, quartet_data.1, show quartetLabels.card = 4 by decide, hy,
    Nat.factorial, Finset.prod_range_succ]

private theorem binary_giraffe : Binary fiveLabels giraffe := by
  let left := Binary.node (Binary.leaf 0) (Binary.leaf 1) (by decide)
  let right := Binary.node (Binary.leaf 2) (Binary.leaf 3) (by decide)
  let quart := Binary.node left right (by decide)
  have g := Binary.node (Binary.leaf 4) quart (by decide)
  convert g using 1 <;> decide

theorem classical_giraffe_witnesses :
    pdaLaw fiveLabels giraffe = 1 / 105 ∧ yuleLaw fiveLabels giraffe = 1 / 90 := by
  have hcard : fiveLabels.card = 5 := by decide
  have hy : ((giraffe.filter fun u => 1 < u.card).prod fun u => (u.card-1 : ℕ)) = 12 := by decide
  norm_num [pdaLaw, yuleLaw, binary_giraffe, hcard, hy, Finset.prod_range_succ]

theorem marked_distinct :
    ¬ SameFamily markedLaw combLaw ∧ ¬ SameFamily markedLaw pdaLaw ∧
      ¬ SameFamily markedLaw yuleLaw := by
  have h4 : quartetLabels.Nonempty := ⟨0, by decide⟩
  have h5 : fiveLabels.Nonempty := ⟨0, by decide⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have he := h quartetLabels h4 balanced
    norm_num [marked_witnesses.1, comb_not_balanced] at he
  · have he := h fiveLabels h5 giraffe
    norm_num [marked_witnesses.2, classical_giraffe_witnesses.1] at he
  · have he := h fiveLabels h5 giraffe
    norm_num [marked_witnesses.2, classical_giraffe_witnesses.2] at he

/-- The marked family violates the uniqueness assertion in Aldous's Conjecture 2. -/
theorem marked_counterexample :
    ProbabilityLaw markedLaw ∧ Exchangeable markedLaw ∧ SamplingConsistent markedLaw ∧
      AllElimination markedLaw ∧ BicombSupport markedLaw ∧
      ¬ SameFamily markedLaw combLaw ∧ ¬ SameFamily markedLaw pdaLaw ∧
      ¬ SameFamily markedLaw yuleLaw :=
  ⟨marked_probability, marked_exchangeable, marked_sampling, marked_elimination,
    marked_support, marked_distinct⟩

/-- A positive four-against-one split whose larger child cannot be balanced. -/
theorem marked_root_witness :
    mass markedLaw fiveLabels (fun h => quartetLabels ∈ h ∧ ({4} : Labels) ∈ h) = 2/15 ∧
    mass markedLaw fiveLabels (fun h => quartetLabels ∈ h ∧ ({4} : Labels) ∈ h ∧
      restrictTree h quartetLabels = balanced ∧ restrictTree h {4} = {{4}}) = 0 ∧
    markedLaw quartetLabels balanced * markedLaw {4} {{4}} = 1/15 := by
  have hx : fiveLabels.Nonempty := by decide
  have hc : 2 ≤ quartetLabels.card := by decide
  have hp : quartetLabels ⊂ fiveLabels := by decide
  have hi : 4 ∈ fiveLabels := by decide
  have hsub : fiveLabels \ quartetLabels = {4} := by decide
  refine ⟨?_, ?_, by rw [marked_witnesses.1, leaf_mass marked_probability, mul_one]⟩
  · refine Eq.trans (marked_probability.mass_congr_binary hx
      (r := fun h => quartetLabels ∈ h) ?_) ?_
    · exact fun _ hb => and_iff_left (binary_singleton hb hi)
    · rw [marked_clade_mass _ _ hc hp, show (fiveLabels.card+1).choose quartetLabels.card = 15 by decide]
      norm_num
  · refine Eq.trans (marked_probability.mass_congr_binary hx
      (r := fun h => quartetLabels ∈ h ∧ restrictTree h quartetLabels = balanced ∧
        restrictTree h (fiveLabels \ quartetLabels) = {{4}}) ?_) ?_
    · intro h hb
      simp [hsub, binary_singleton hb hi]
    · rw [marked_clade_trees hc hp, comb_not_balanced, mul_zero, zero_mul]

/-- The labelled conditional product identity required by Markov branching fails. -/
theorem marked_not_markov : ¬ MarkovBranching markedLaw := by
  intro h
  have e := h fiveLabels quartetLabels (by decide) (by decide) balanced {{4}}
  obtain ⟨h₁, h₂, h₃⟩ := marked_root_witness
  rw [show fiveLabels \ quartetLabels = {4} by decide, h₁, h₂, mul_assoc, h₃] at e
  norm_num at e

theorem product_distinct :
    ¬ SameFamily productLaw combLaw ∧ ¬ SameFamily productLaw pdaLaw ∧
    ¬ SameFamily productLaw yuleLaw ∧ ¬ SameFamily productLaw markedLaw := by
  have h₄ : quartetLabels.Nonempty := by decide
  have h₅ : fiveLabels.Nonempty := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := h _ h₄ balanced
    norm_num [product_balanced, comb_not_balanced] at e
  · have e := h _ h₅ giraffe
    norm_num [product_giraffe, classical_giraffe_witnesses.1] at e
  · have e := h _ h₅ giraffe
    norm_num [product_giraffe, classical_giraffe_witnesses.2] at e
  · have e := h _ h₄ balanced
    norm_num [product_balanced, marked_witnesses.1] at e

/-- A full-support exchangeable family satisfies Aldous's deletion requirement
and violates the proposed classification. -/
theorem product_counterexample :
    ProbabilityLaw productLaw ∧ Exchangeable productLaw ∧ SamplingConsistent productLaw ∧
    AllElimination productLaw ∧ FullSupport productLaw ∧ ¬ MarkovBranching productLaw ∧
    ¬ SameFamily productLaw combLaw ∧ ¬ SameFamily productLaw pdaLaw ∧
    ¬ SameFamily productLaw yuleLaw ∧ ¬ SameFamily productLaw markedLaw :=
  ⟨product_probability,product_exchangeable,product_sampling,product_elimination,
    product_full,product_not_markov,product_distinct⟩

end Bicomb
