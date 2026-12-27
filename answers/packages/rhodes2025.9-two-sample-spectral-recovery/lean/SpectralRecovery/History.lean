import SpectralRecovery.Kernel
import SpectralRecovery.Recovery

/-!
# Actual edge histories yield the recovered spectral profile

A dated edge has one birth and one death in the input graph. Between those
endpoints, its chronological history consists only of exponential flows and
vertices not incident to that edge. `Persists` records precisely those actual
finite operations, rather than assuming a spectral coefficient or density.
The positivity evidence comes from `Kernel.Evolved` at the edge's birth.
-/

noncomputable section
open scoped BigOperators

namespace SpectralRecovery
namespace History

open Kernel
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The complete finite evolution while a fixed population edge is alive.
Split/merge constructors require the tracked edge to be untouched. Hence a
retired label cannot be restarted inside one such edge lifetime. -/
inductive Persists (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E) :
    ℝ → PairState E → Prop
  | born : Persists κ e b B b B
  | flow (t s : ℝ) (P : PairState E) (prev : Persists κ e b B t P)
      (hs : 0 ≤ s) : Persists κ e b B (t + s) (survive κ s P)
  | split (t : ℝ) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Persists κ e b B t P) (hec : e ≠ c) (hel : e ≠ l) (her : e ≠ r) :
      Persists κ e b B t (push P (splitKernel c l r γ ρ))
  | merge (t : ℝ) (P : PairState E) (C : Finset E) (p : E)
      (prev : Persists κ e b B t P) (heC : e ∉ C) (hep : e ≠ p) :
      Persists κ e b B t (push P (mergeKernel C p))

/-- The diagonal survival formula is proved for an arbitrary finite sequence
of literal intervening population events. -/
theorem persistent_diagonal (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E)
    (t : ℝ) (P : PairState E) (hh : Persists κ e b B t P) :
    P e e = B e e * Real.exp (-κ e * (t - b)) := by
  induction hh with
  | born => simp
  | flow t s P prev hs ih =>
      simp only [survive, if_true, ih]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  | split t P c l r γ ρ prev hec hel her ih =>
      rw [split_untouched_diagonal P c l r e γ ρ hec hel her]
      exact ih
  | merge t P C p prev heC hep ih =>
      rw [merge_untouched_diagonal P C p e heC hep]
      exact ih

def edgeFromBirth (κ : E → ℝ) (birth : E → ℝ) (death : E → Option ℝ)
    (B : E → PairState E) (e : E) : ExpEdge where
  rate := κ e
  birth := birth e
  death := death e
  amplitude := κ e * B e e e * Real.exp (κ e * birth e)

/-- Positive spectral amplitudes are consequences of an actual reachable
birth state, not parameters assumed to satisfy the desired profile formula. -/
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

/-- Sum the actual event-state hazards. Histories derive each live diagonal
from its birth; support supplies zero for every inactive edge. This proves the
full density/profile bridge on every event-free time, for arbitrary edge count. -/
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
    simp only [ExpEdge.coeff, if_pos he]
    change κ e * P e e =
      (κ e * B e e e * Real.exp (κ e * birth e)) * Real.exp (-κ e * t)
    rw [hp]
    simpa only [mul_assoc] using absolute_density_term (κ e) (B e e e) (birth e) t
  · simp [ExpEdge.coeff, he, hz e he]

/-- The model-derived density, not a free spectrum, uniquely determines all
positive separated lifetime records. The two finite edge universes may differ.

The explicit `htrace` hypotheses supply actual finite edge histories and
inactive-edge zeros. `density_from_actual_histories` derives the profile
identity from these operations; the identity is not an input assumption. -/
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
