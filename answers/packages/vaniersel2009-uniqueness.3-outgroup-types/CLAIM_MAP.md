# Scope of the Lean proofs

| Manuscript step | Lean coverage |
| --- | --- |
| Admissible outgroup classes | `compatible_iff_coefficients` proves that agreement on every eligible pair is equivalent to a coefficient per pair and outgroup type. The manuscript relates agreement to independent sets and uses independent-set covers to minimize the number of classes. |
| Split reward | `crossing_eq_profile` and `split_score_eq_profiles` prove both directed contributions and their sum for disjoint child subsets. The manuscript gives the tree recurrence, bit complexity and traceback. |
| Recovering disjoint splits | `profiles_of_covered_union_disjoint` proves that parents with the sum of the prescribed child profiles admit only disjoint pairs in the union convolution. |
| Zeta product | `zeta_cover_product` and `zeta_injective` identify the exact union convolution from the product of the zeta transforms. The executable uses fast zeta transforms and Möbius inversion. |
| Maximum in the highest digit | `score_digit_bounds` proves the two bounding powers when the number of candidates is below the base and an optimum is attained. This supplies the exact score decoding rule. |
