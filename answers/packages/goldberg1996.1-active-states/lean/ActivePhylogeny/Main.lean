module

public import ActivePhylogeny.Defs

@[expose] public section

open scoped BigOperators

namespace ActivePhylogeny

theorem signature_limit {k : ℕ} (S C : Finset (Row k)) (ell : ℕ) :
    (restrictions S C ell).card ≤ 2 ^ (activeStates S ell).card := by
  sorry

theorem component_compression
    {k : ℕ} (S : Finset (Row k)) (ell : ℕ) (hell : 1 ≤ ell)
    (hS : S.Nonempty) (pieces : Finset (Finset (Row k)))
    (hpieces : ∀ C ∈ pieces, C.Nonempty)
    (hcover : pieces.biUnion id = S)
    (hdisjoint : ∀ C ∈ pieces, ∀ D ∈ pieces, C ≠ D → Disjoint C D)
    (hactive : ∀ B ∈ activeStates S ell, ∃ C ∈ pieces, block S B ⊆ C) :
    admits S ell false ↔ ∀ C ∈ pieces, abstractAdmits (restrictions S C ell) ell := by
  sorry

theorem quota_criterion
    {k : ℕ} (S : Finset (Row k)) (ell : ℕ) :
    quotaForest S ell ↔ ∀ U : Finset (State k), U ⊆ activeStates S ell →
      (∑ B ∈ U, needed S ell B) ≤ rankOf S (U.biUnion (edgeCopies S)) := by
  sorry

theorem quota_forest_phylogeny
    {k : ℕ} (S : Finset (Row k)) (ell : ℕ) (hS : S.Nonempty)
    (hell : 1 ≤ ell) (hF : quotaForest S ell) :
    admits S ell true := by
  sorry

theorem strict_frequency
    {k : ℕ} (S : Finset (Row k)) (ell b : ℕ) (hS : S.Nonempty)
    (hell : 1 ≤ ell) (hcap : ∀ B ∈ allStates S, (block S B).card ≤ b)
    (hstrict : b ≤ ell ∨ k * (b-ell) < b) :
    admits S ell true := by
  sorry

theorem shared_pair_boundary
    {k : ℕ} (hk : 2 < k) (S : Finset (Row k)) (ell b : ℕ) (hell : 1 ≤ ell)
    (hbound : b > ell ∧ k*(b-ell) = b) (hsat : saturated S ell b)
    (x y : Row k) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hshare : k < 2 * ((activeStates S ell).filter
      (fun B => x ∈ block S B ∧ y ∈ block S B)).card) :
    admits S ell true := by
  sorry

theorem linear_boundary
    {k : ℕ} (hk : 2 < k) (S : Finset (Row k)) (ell b : ℕ) (hell : 1 ≤ ell)
    (hbound : b > ell ∧ k*(b-ell) = b) (hsat : saturated S ell b)
    (hlinear : ∀ B ∈ activeStates S ell, ∀ D ∈ activeStates S ell,
      B ≠ D → (block S B ∩ block S D).card ≤ 1) :
    ¬ admits S ell true := by
  sorry

theorem latin_example :
    admits latinRows 2 false ∧ ¬ admits latinRows 2 true := by
  sorry

end ActivePhylogeny
