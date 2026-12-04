import SignedFragments.Defs

open scoped BigOperators
open SignedFragments

namespace SignedFragmentsChallenge

theorem projection_appends {A I : Type*} (u v : I → List (List A)) (i : I) :
    raw (fun j => u j ++ v j) i = raw u i ++ raw v i := by
  simp [raw, flatten]

theorem positive_fragments_keep_null_emissions {A : Type*} (word : List (List A))
    (h : ∀ token ∈ word, token ≠ []) :
    flatten word = [] ↔ word = [] := by
  cases word with
  | nil => simp [flatten]
  | cons token rest =>
    have htoken := h token (by simp)
    simp [flatten, htoken]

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
  unfold projectionConvolution
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro s hs
  have h : raw (fun i => emitPrefix p i ++ emitSuffix s i) =
      fun i => raw (emitPrefix p) i ++ raw (emitSuffix s) i :=
    funext (fun i => projection_appends (emitPrefix p) (emitSuffix s) i)
  rw [h]

theorem group_by_partition {Label Partition : Type*} [DecidableEq Partition]
    (labelings : Finset Label) (partitions : Finset Partition)
    (part : Label → Partition) (coeff : Label → ℝ) (kernel : Partition → ℝ)
    (covers : ∀ mode ∈ labelings, part mode ∈ partitions) :
    (∑ mode ∈ labelings, coeff mode * kernel (part mode)) =
      ∑ p ∈ partitions, assignPartition labelings part coeff p * kernel p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to covers (fun mode => coeff mode * kernel (part mode))]
  apply Finset.sum_congr rfl
  intro p hp
  rw [assignPartition, Finset.sum_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mode hmode
  by_cases h : part mode = p <;> simp [h]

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
  classical
  let measure (K : I → ℕ) := ∑ i, K i
  have equal : ∀ k, ∀ K, measure K = k → f K = g K := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro K hk
      rw [recF K, recG K]
      unfold signedPrefixStep
      congr 2
      apply Finset.sum_congr rfl
      intro x hx
      by_cases fits : ∀ i, width x i ≤ K i
      · simp only [ite_eq_left fits]
        obtain ⟨i, hi⟩ := advance x hx
        have lt : measure (fun j => K j - width x j) < k := by
          rw [← hk]
          apply Finset.sum_lt_sum (fun j _ => Nat.sub_le (K j) (width x j))
          exact ⟨i, Finset.mem_univ _, by have := fits i; omega⟩
        rw [ih _ lt _ rfl]
      · simp [fits]
  exact funext (fun K => equal (measure K) K rfl)

theorem pair_axis_generating_identity (rho eta s : ℝ)
    (first : 1 - rho * s ≠ 0)
    (_second : 1 - (rho + eta * (1 - rho)) * s ≠ 0) :
    1 / (1 - eta * oneFragmentPGF rho s) = pairAxisPGF rho eta s := by
  unfold oneFragmentPGF pairAxisPGF
  have h :
      1 - eta * ((1 - rho) * s / (1 - rho * s)) =
        (1 - (rho + eta * (1 - rho)) * s) / (1 - rho * s) := by
    field_simp
    ring
  rw [h, div_div_eq_mul_div, one_mul]

theorem fixed_unit_coefficient_obstruction (rho eta pi : ℝ)
    (positiveRho : 0 < rho) (positivePi : 0 < pi) :
    ¬ ∃ fixed : ℝ, fixed = eta * (1 - rho) * pi ∧
      fixed = (rho + eta * (1 - rho)) * pi := by
  rintro ⟨fixed, first, second⟩
  have h := mul_pos positiveRho positivePi
  nlinarith

end SignedFragmentsChallenge
