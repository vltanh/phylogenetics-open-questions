import Mathlib

/-! Independent Challenge; the only intentional holes are these three targets. -/
namespace SingletonObstructions

variable {Taxon : Type*} [Fintype Taxon] [DecidableEq Taxon]

def StrictThree (d : Taxon → Taxon → ℚ) (a b c : Taxon) : Prop :=
  (d a b < d a c ∧ d a c = d b c) ∨
  (d a c < d a b ∧ d a b = d b c) ∨
  (d b c < d a b ∧ d a b = d a c)

def ValidTriple (d : Taxon → Taxon → ℚ) (t : Finset Taxon) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
    a ≠ b → a ≠ c → b ≠ c → StrictThree d a b c

def ValidOn (d : Taxon → Taxon → ℚ) (S : Finset Taxon) : Prop :=
  ∀ t : Finset Taxon, t ⊆ S → t.card = 3 → ValidTriple d t

noncomputable def Forbidden (d : Taxon → Taxon → ℚ) : Finset (Finset Taxon) := by
  classical
  exact Finset.univ.filter (fun t => t.card = 3 ∧ ¬ ValidTriple d t)

def Hits (d : Taxon → Taxon → ℚ) (K : Finset Taxon) : Prop :=
  ∀ t ∈ Forbidden d, ¬ Disjoint t K


end SingletonObstructions

namespace SingletonObstructionsChallenge
open SingletonObstructions

variable {Taxon : Type*} [Fintype Taxon] [DecidableEq Taxon]

theorem valid_remainder_iff_hits (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    ValidOn d (Finset.univ \ K) ↔ Hits d K := by
  sorry

theorem hits_iff_no_forbidden_subset (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    Hits d K ↔ ∀ t ∈ Forbidden d, ¬ t ⊆ (Finset.univ \ K) := by
  sorry

theorem disjoint_packing_lower_bound
    (M : Finset (Finset Taxon)) (K : Finset Taxon)
    (hsep : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t)
    (hhit : ∀ s ∈ M, ∃ x, x ∈ s ∧ x ∈ K) :
    M.card ≤ K.card := by
  sorry

end SingletonObstructionsChallenge
