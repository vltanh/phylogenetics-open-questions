module

public import MissingGG.Entropy

@[expose] public section
namespace MissingGG
open scoped BigOperators

variable {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]

/-- Each subset-restricted likelihood is the zeta transform of exact
presence-set probabilities. The law on assignments is completely arbitrary. -/
theorem subset_zeta (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    subsetMass w b S = ∑ U ∈ S.powerset, exactMass w b U := by
  classical
  unfold subsetMass exactMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hb : b x ⊆ S
  · simp [Finset.mem_powerset, hb, eq_comm]
  · simp [Finset.mem_powerset, hb, eq_comm]

/-- Ascending-cardinality subset inversion: this is the extraction algorithm
used after at most 2^k ordinary pruning calls. -/
theorem presence_inversion (w : A → ℝ) (b : A → Finset K) (S : Finset K) :
    exactMass w b S = subsetMass w b S -
      ∑ U ∈ S.powerset.erase S, exactMass w b U := by
  classical
  have hmem : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl S)
  have he := Finset.sum_erase_add (s := S.powerset) (f := fun U => exactMass w b U) hmem
  rw [← subset_zeta] at he
  linarith

theorem presence_nonneg (w : A → ℝ) (hw : ∀ x, 0 ≤ w x)
    (b : A → Finset K) (S : Finset K) : 0 ≤ exactMass w b S := by
  unfold exactMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact hw x
  · exact le_refl 0

theorem presence_total (w : A → ℝ) (b : A → Finset K) :
    (∑ S : Finset K, exactMass w b S) = ∑ x, w x := by
  classical
  simp only [exactMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem presence_empty (w : A → ℝ) (b : A → Finset K)
    (hb : ∀ x, (b x).Nonempty) : exactMass w b ∅ = 0 := by
  unfold exactMass
  apply Finset.sum_eq_zero
  intro x _
  simp [(hb x).ne_empty]

/-- Conditional extraction is normalization by the observed-site likelihood. -/
theorem conditional_presence_total (w : A → ℝ) (b : A → Finset K)
    (hz : ∑ x, w x ≠ 0) :
    (∑ S : Finset K, exactMass w b S / (∑ x, w x)) = 1 := by
  rw [← Finset.sum_div, presence_total, div_self hz]

/-- The bin count is fixed by alphabet size, independently of taxon number. -/
theorem dna_presence_bins : (Finset.univ : Finset (Finset (Fin 4))).card - 1 = 15 := by
  norm_num [Fintype.card_finset]

variable {Ω C : Type*} [Fintype Ω] [Fintype C] [DecidableEq C]

/-- Expectations can be computed from the pushforward observed-data law. -/
theorem expect_pushforward (P : Law Ω) (g : Ω → C) (f : C → ℝ) :
    P.expect (fun ω => f (g ω)) =
      ∑ z, (∑ ω, if g ω = z then P.weight ω else 0) * f z := by
  classical
  unfold Law.expect
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [ite_mul]

theorem expect_invariant_of_pushforward {Λ : Type*} [Fintype Λ]
    (P : Law Ω) (Q : Law Λ) (g : Ω → C) (g' : Λ → C) (f : C → ℝ)
    (hp : ∀ z, (∑ ω, if g ω = z then P.weight ω else 0) =
      ∑ η, if g' η = z then Q.weight η else 0) :
    P.expect (fun ω => f (g ω)) = Q.expect (fun η => f (g' η)) := by
  rw [expect_pushforward, expect_pushforward]
  simp_rw [hp]

/-- A completely missing column has only the empty observed bin. Its
histogram is deterministic and therefore contributes no entropy uncertainty. -/
theorem constant_histogram_gap {J : Type*} [Fintype J]
    (P : Law Ω) (y : J → ℝ) (ε : ℝ) : jensenGap P (fun _ => y) ε = 0 := by
  have hm : mean P (fun _ => y) = y := by funext j; exact expect_const P (y j)
  rw [jensenGap, hm, entropyMoment, expect_const, sub_self]

end MissingGG
