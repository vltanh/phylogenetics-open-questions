import SignedFragments.Defs

open scoped BigOperators
open SignedFragments

namespace SignedFragmentsChallenge

theorem projection_appends {A I : Type*} (u v : I → List (List A)) (i : I) :
    raw (fun j => u j ++ v j) i = raw u i ++ raw v i := by
  sorry

theorem positive_fragments_keep_null_emissions {A : Type*} (word : List (List A))
    (h : ∀ token ∈ word, token ≠ []) :
    flatten word = [] ↔ word = [] := by
  sorry

theorem project_signed_convolution {A I Prefix Suffix : Type*}
    [Fintype I]
    (prefixes : Finset Prefix) (suffixes : Finset Suffix)
    (emitPrefix : Prefix → I → List (List A))
    (emitSuffix : Suffix → I → List (List A))
    (prefixMass : Prefix → ℝ) (signedSuffixMass : Suffix → ℝ)
    (words : I → List A) [DecidableEq (I → List A)] :
    (∑ p ∈ prefixes, ∑ s ∈ suffixes,
      if raw (fun i => emitPrefix p i ++ emitSuffix s i) = words
      then prefixMass p * signedSuffixMass s else 0) =
      projectionConvolution prefixes suffixes
        (fun p => raw (emitPrefix p)) (fun s => raw (emitSuffix s))
        (fun a b i => a i ++ b i) prefixMass signedSuffixMass words := by
  sorry

theorem group_by_partition {Label Partition : Type*} [DecidableEq Partition]
    (labelings : Finset Label) (partitions : Finset Partition)
    (part : Label → Partition) (coeff : Label → ℝ) (kernel : Partition → ℝ)
    (covers : ∀ mode ∈ labelings, part mode ∈ partitions) :
    (∑ mode ∈ labelings, coeff mode * kernel (part mode)) =
      ∑ p ∈ partitions, assignPartition labelings part coeff p * kernel p := by
  sorry

theorem divide_out_silent_mass (emptyCoefficient likelihood prefactor contribution : ℝ)
    (positive : 0 < emptyCoefficient)
    (identity : emptyCoefficient * likelihood + contribution = prefactor) :
    likelihood = (prefactor - contribution) / emptyCoefficient := by
  apply (eq_div_iff (ne_of_gt positive)).2
  linarith [mul_comm emptyCoefficient likelihood]

theorem scalar_prefix_uniqueness {I Step : Type*}
    [Fintype I] [DecidableEq (I → ℕ)]
    (advances : Finset Step) (width : Step → I → ℕ)
    (weight : (I → ℕ) → Step → ℝ) (prefactor emptyCoeff : ℝ)
    (advance : ∀ x ∈ advances, ∃ i, 0 < width x i)
    (f g : (I → ℕ) → ℝ)
    (recF : ∀ K, f K = signedPrefixStep advances width weight prefactor emptyCoeff f K)
    (recG : ∀ K, g K = signedPrefixStep advances width weight prefactor emptyCoeff g K) :
    f = g := by
  sorry

theorem pair_axis_generating_identity (rho eta s : ℝ)
    (first : 1 - rho * s ≠ 0)
    (second : 1 - (rho + eta * (1 - rho)) * s ≠ 0) :
    1 / (1 - eta * oneFragmentPGF rho s) = pairAxisPGF rho eta s := by
  sorry

theorem fixed_unit_coefficient_obstruction (rho eta pi : ℝ)
    (positiveRho : 0 < rho) (positivePi : 0 < pi) :
    ¬ ∃ fixed : ℝ, fixed = eta * (1 - rho) * pi ∧
      fixed = (rho + eta * (1 - rho)) * pi := by
  rintro ⟨fixed, first, second⟩
  have h := mul_pos positiveRho positivePi
  nlinarith

end SignedFragmentsChallenge
