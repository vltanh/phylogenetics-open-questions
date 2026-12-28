module

public import SpectralRecovery.Kernel
public import SpectralRecovery.Recovery

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SpectralRecovery
namespace History

open Kernel
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- `lem:visibility` The diagonal survives exponentially through every untouched event. -/
theorem persistent_diagonal (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E)
    (t : ℝ) (P : PairState E) (hh : Persists κ e b B t P) :
    P e e = B e e * Real.exp (-κ e * (t - b)) := by
  induction hh with
  | born => simp
  | flow t s P prev hs ih =>
      simp only [survive, ite_true, ih]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  | split t P c l r γ ρ prev hec hel her ih =>
      rw [split_untouched_diagonal P c l r e γ ρ hec hel her]
      exact ih
  | merge t P C p prev heC hep ih =>
      rw [merge_untouched_diagonal P C p e heC hep]
      exact ih

/-- `lem:visibility` Reachable birth states supply strictly positive spectral amplitudes. -/
theorem records_from_reachable_births_valid (κ : E → ℝ) (h : E)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (S : E → Finset E) (hκ : ∀ e, 0 < κ e)
    (hB : ∀ e, Evolved κ h (S e) (B e)) (hmem : ∀ e, e ∈ S e)
    (hlife : ∀ e d, death e = some d → birth e < d) :
    ∀ e, (edgeFromBirth κ birth death B e).Valid := by
  intro e
  refine ⟨hκ e, ?_, ?_⟩
  · exact evolved_amplitude_positive κ h (S e) (B e) (hB e) e (hmem e) (hκ e) (birth e)
  · exact hlife e

/-- `lem:visibility` Summing the live state hazards gives the interval profile. -/
theorem density_from_actual_histories (κ : E → ℝ)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (P : PairState E) (t : ℝ)
    (hh : ∀ e, (edgeFromBirth κ birth death B e).Active t →
      Persists κ e (birth e) (B e) t P)
    (hz : ∀ e, ¬ (edgeFromBirth κ birth death B e).Active t → P e e = 0) :
    (∑ e : E, κ e * P e e) = profileDensity (edgeFromBirth κ birth death B) t := by
  unfold profileDensity
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : (edgeFromBirth κ birth death B e).Active t
  · have hp := persistent_diagonal κ e (birth e) (B e) t P (hh e he)
    simp only [ExpEdge.coeff, ite_eq_left he]
    change κ e * P e e =
      (κ e * B e e e * Real.exp (κ e * birth e)) * Real.exp (-κ e * t)
    rw [hp]
    simpa only [mul_assoc] using absolute_density_term (κ e) (B e e e) (birth e) t
  · simp [ExpEdge.coeff, he, hz e he]

/-- `thm:tracking` Reachable separated histories with equal densities have identical records. -/
theorem model_derived_profiles_identifiable
    {F : Type*} [Fintype F] [DecidableEq F]
    (κ : E → ℝ) (κ' : F → ℝ)
    (b : E → ℝ) (b' : F → ℝ)
    (d : E → Option ℝ) (d' : F → Option ℝ)
    (B : E → PairState E) (B' : F → PairState F)
    (h : E) (h' : F) (S : E → Finset E) (S' : F → Finset F)
    (hκ : ∀ e, 0 < κ e) (hκ' : ∀ e, 0 < κ' e)
    (hB : ∀ e, Evolved κ h (S e) (B e))
    (hB' : ∀ e, Evolved κ' h' (S' e) (B' e))
    (hmem : ∀ e, e ∈ S e) (hmem' : ∀ e, e ∈ S' e)
    (hlife : ∀ e t, d e = some t → b e < t)
    (hlife' : ∀ e t, d' e = some t → b' e < t)
    (hsep : Function.Injective κ) (hsep' : Function.Injective κ')
    (P : ℝ → PairState E) (P' : ℝ → PairState F)
    (htrace : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ b d B) →
      (∀ e, (edgeFromBirth κ b d B e).Active t →
        Persists κ e (b e) (B e) t (P t)) ∧
      (∀ e, ¬ (edgeFromBirth κ b d B e).Active t → P t e e = 0))
    (htrace' : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∀ e, (edgeFromBirth κ' b' d' B' e).Active t →
        Persists κ' e (b' e) (B' e) t (P' t)) ∧
      (∀ e, ¬ (edgeFromBirth κ' b' d' B' e).Active t → P' t e e = 0))
    (heq : ∀ t,
      t ∉ profileEndpoints (edgeFromBirth κ b d B) ∪
        profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∑ e : E, κ e * P t e e) = ∑ e : F, κ' e * P' t e e) :
    (∀ e, ∃! f, edgeFromBirth κ b d B e = edgeFromBirth κ' b' d' B' f) ∧
    (∀ f, ∃! e, edgeFromBirth κ' b' d' B' f = edgeFromBirth κ b d B e) := by
  apply separated_profiles_identifiable
    (edgeFromBirth κ b d B) (edgeFromBirth κ' b' d' B')
    (records_from_reachable_births_valid κ h b d B S hκ hB hmem hlife)
    (records_from_reachable_births_valid κ' h' b' d' B' S' hκ' hB' hmem' hlife')
    hsep hsep'
  intro t ht
  have htE : t ∉ profileEndpoints (edgeFromBirth κ b d B) :=
    fun hm => ht (Finset.mem_union_left _ hm)
  have htF : t ∉ profileEndpoints (edgeFromBirth κ' b' d' B') :=
    fun hm => ht (Finset.mem_union_right _ hm)
  have he := htrace t htE
  have hf := htrace' t htF
  rw [← density_from_actual_histories κ b d B (P t) t he.1 he.2,
    ← density_from_actual_histories κ' b' d' B' (P' t) t hf.1 hf.2]
  exact heq t ht

end History
end SpectralRecovery
