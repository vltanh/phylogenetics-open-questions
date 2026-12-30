module

public import Discordance.Moments

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]

lemma union_card (x : I → J → ℝ) (y : K → J → ℝ) :
    (nodes x ∪ nodes y).card ≤ 2^Fintype.card I + 2^Fintype.card K - 1 := by
  have hp : 0 < (nodes x ∩ nodes y).card :=
    card_pos.mpr ⟨1, mem_inter.mpr ⟨one_node _, one_node _⟩⟩
  have he := card_union_add_card_inter (nodes x) (nodes y)
  have hx := node_card x
  have hy := node_card y
  omega

variable [DecidableEq I] [DecidableEq K]

/-- `thm:moment` Sampling through total degree one less than the union size determines the spectrum. -/
theorem spectral_match (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n < (nodes x ∪ nodes y).card → observation x f n = observation y g n) ↔
    spectrum x f = spectrum y g := by
  let U := nodes x ∪ nodes y
  have h₁ : nodes x ⊆ U := subset_union_left
  have h₂ : nodes y ⊆ U := subset_union_right
  constructor
  · intro hm
    have hz (n) (hn : degreeOf n < U.card) :
        ∑ u ∈ U, moment u n * (spectrum x f u - spectrum y g u) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← observation_sum _ _ _ h₁,
        ← observation_sum _ _ _ h₂, hm n hn, sub_self]
    funext u
    by_cases hu : u ∈ U
    · exact sub_eq_zero.mp (separate_weights U _ hz u hu)
    rw [spectrum_away _ _ (fun h => hu (h₁ h)), spectrum_away _ _ (fun h => hu (h₂ h))]
  · intro hs n _
    rw [observation_sum _ _ _ h₁ n, observation_sum _ _ _ h₂ n, hs]

/-- `thm:moment` Equal spectra characterize equality of the entire panel. -/
theorem panel_match (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    observation x f = observation y g ↔ spectrum x f = spectrum y g := by
  constructor
  · intro h
    exact (spectral_match x y f g).mp (fun n _ => congrFun h n)
  · intro hs
    funext n
    rw [observation_sum _ _ (nodes x ∪ nodes y) subset_union_left n,
      observation_sum _ _ (nodes x ∪ nodes y) subset_union_right n, hs]

/-- `thm:moment` The opportunity counts alone give a finite test for all exposures. -/
theorem panel_cutoff (x : I → J → ℝ) (y : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n ≤ 2^Fintype.card I + 2^Fintype.card K - 2 →
      observation x f n = observation y g n) ↔ observation x f = observation y g := by
  refine ⟨fun h => ?_, fun h n _ => congrFun h n⟩
  rw [panel_match, ← spectral_match]
  intro n hn
  have hu := union_card x y
  exact h n (by omega)

end Discordance.Proof
