module
public import DuplicateQuotient.Defs
@[expose] public section
open scoped BigOperators
namespace DuplicateQuotient

open scoped Classical

theorem profile_choice_card {K : Type*} [Fintype K] (n a : K → ℕ) :
    Fintype.card (ProfileChoices n a) = ∏ c, (n c).choose (a c) := by
  classical
  simp [ProfileChoices, Fintype.card_pi, Fintype.card_finset_len]

/-- Equal-profile subset fibres have the factorial size used by uniform relabelling. -/
theorem hypergeometric_fibre_identity {K : Type*} [Fintype K] (n a : K → ℕ)
    (ha : ∀ c, a c ≤ n c) :
    (∏ c, (n c).choose (a c)) *
      (∏ c, (a c).factorial * (n c - a c).factorial) = ∏ c, (n c).factorial := by
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (ha c)

/-- For the actual distinct clades with a specified profile, the count over the
    product of colour-wise subset choices is the named-clade conditional support. -/
theorem named_clade_support {K : Type*} [Fintype K] (n a : K → ℕ)
    (clades : Finset (ProfileChoices n a)) :
    mean (fun s : ProfileChoices n a => if s ∈ clades then 1 else 0) =
      (clades.card : ℝ) / (∏ c, (n c).choose (a c) : ℕ) := by
  classical
  simp [mean, profile_choice_card, Finset.sum_boole]

end DuplicateQuotient
