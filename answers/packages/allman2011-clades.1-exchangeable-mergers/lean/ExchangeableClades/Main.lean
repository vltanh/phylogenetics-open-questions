module

public import ExchangeableClades.Model
public import ExchangeableClades.Exchangeability
public import ExchangeableClades.LambdaRates
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExchangeableClades

variable {α β Ω Ξ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype β] [Fintype Ω] [Fintype Ξ] {r : ℕ}

/-- Quantitative reconstruction at a species triple cut. The unresolved component is
the explicit partition-merger model; its score equality is proved, not hypothesized. -/
theorem cut_gap (p : Ω → ℝ) (H : Ω → Forest α) (q : Ξ → ℝ)
    (s : Ξ → Schedule β r) (tag : Ξ → α → β) {a b c : α}
    (hp : ∀ ω, 0 ≤ p ω)
    (hH : ∀ ω, Laminar (H ω)) (hresolved : ∀ ω, Resolves (H ω) a b c)
    (hab : ∀ ξ, tag ξ a ≠ tag ξ b) (hac : ∀ ξ, tag ξ a ≠ tag ξ c)
    (hbc : ∀ ξ, tag ξ b ≠ tag ξ c)
    (ha : ∀ ξ i, tag ξ a ∈ (s ξ).active i)
    (hb : ∀ ξ i, tag ξ b ∈ (s ξ).active i)
    (hc : ∀ ξ i, tag ξ c ∈ (s ξ).active i) :
    (∑ ω, p ω) ≤ cutScore p H q s tag a b - cutScore p H q s tag a c ∧
      cutScore p H q s tag a c = cutScore p H q s tag b c := by
  have hunresolved₁ :
      (∑ ξ, q ξ * weightedScore (s ξ) (tag ξ a) (tag ξ b)) =
      ∑ ξ, q ξ * weightedScore (s ξ) (tag ξ a) (tag ξ c) := by
    apply Finset.sum_congr rfl
    intro ξ _
    rw [unresolved_pair_equal (s ξ) (hab ξ) (hac ξ) (hb ξ) (hc ξ)]
  have hunresolved₂ :
      (∑ ξ, q ξ * weightedScore (s ξ) (tag ξ a) (tag ξ c)) =
      ∑ ξ, q ξ * weightedScore (s ξ) (tag ξ b) (tag ξ c) := by
    apply Finset.sum_congr rfl
    intro ξ _
    rw [unresolved_cross_equal (s ξ) (hac ξ).symm (hbc ξ).symm (ha ξ) (hb ξ)]
  have hcross :
      (∑ ω, p ω * (sharedClades (H ω) a c : ℝ)) =
      ∑ ω, p ω * (sharedClades (H ω) b c : ℝ) := by
    apply Finset.sum_congr rfl
    intro ω _
    rw [resolved_cross_equal (hH ω) (hresolved ω)]
  have hbound :
      (∑ ω, p ω * (sharedClades (H ω) a c : ℝ)) + (∑ ω, p ω) ≤
      ∑ ω, p ω * (sharedClades (H ω) a b : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    have hnat := resolved_advantage (hH ω) (hresolved ω)
    have hreal : (sharedClades (H ω) a c : ℝ) + 1 ≤
        (sharedClades (H ω) a b : ℝ) := by exact_mod_cast hnat
    have hm := mul_le_mul_of_nonneg_left hreal (hp ω)
    simpa [mul_add] using hm
  constructor
  · unfold cutScore
    rw [hunresolved₁]
    linarith
  · unfold cutScore
    rw [hcross, hunresolved₂]

/-- Positive resolved mass makes the decoded rooted triple strict. -/
theorem cut_recovers_triple (p : Ω → ℝ) (H : Ω → Forest α) (q : Ξ → ℝ)
    (s : Ξ → Schedule β r) (tag : Ξ → α → β) {a b c : α}
    (hp : ∀ ω, 0 ≤ p ω) (hpositive : 0 < ∑ ω, p ω)
    (hH : ∀ ω, Laminar (H ω)) (hresolved : ∀ ω, Resolves (H ω) a b c)
    (hab : ∀ ξ, tag ξ a ≠ tag ξ b) (hac : ∀ ξ, tag ξ a ≠ tag ξ c)
    (hbc : ∀ ξ, tag ξ b ≠ tag ξ c)
    (ha : ∀ ξ i, tag ξ a ∈ (s ξ).active i)
    (hb : ∀ ξ i, tag ξ b ∈ (s ξ).active i)
    (hc : ∀ ξ i, tag ξ c ∈ (s ξ).active i) :
    cutScore p H q s tag a c < cutScore p H q s tag a b ∧
      cutScore p H q s tag a c = cutScore p H q s tag b c := by
  obtain ⟨hgap, heq⟩ := cut_gap p H q s tag hp hH hresolved hab hac hbc ha hb hc
  exact ⟨by linarith, heq⟩

/-- The same reconstruction theorem with resolved genealogies constructed from
legal merger histories, so laminarity is discharged by merger semantics. -/
theorem legal_cut_recovers_triple [Fintype α] {t : ℕ}
    (p : Ω → ℝ) (resolvedSchedule : Ω → Schedule α t)
    (resolvedHistory : Ω → History α t) (q : Ξ → ℝ)
    (s : Ξ → Schedule β r) (tag : Ξ → α → β) {a b c : α}
    (hp : ∀ ω, 0 ≤ p ω) (hpositive : 0 < ∑ ω, p ω)
    (hlegal : ∀ ω, Legal (resolvedSchedule ω) (resolvedHistory ω))
    (hresolved : ∀ ω, Resolves (eventClades (resolvedHistory ω)) a b c)
    (hab : ∀ ξ, tag ξ a ≠ tag ξ b) (hac : ∀ ξ, tag ξ a ≠ tag ξ c)
    (hbc : ∀ ξ, tag ξ b ≠ tag ξ c)
    (ha : ∀ ξ i, tag ξ a ∈ (s ξ).active i)
    (hb : ∀ ξ i, tag ξ b ∈ (s ξ).active i)
    (hc : ∀ ξ i, tag ξ c ∈ (s ξ).active i) :
    cutScore p (fun ω => eventClades (resolvedHistory ω)) q s tag a c <
      cutScore p (fun ω => eventClades (resolvedHistory ω)) q s tag a b ∧
    cutScore p (fun ω => eventClades (resolvedHistory ω)) q s tag a c =
      cutScore p (fun ω => eventClades (resolvedHistory ω)) q s tag b c := by
  exact cut_recovers_triple p _ q s tag hp hpositive
    (fun ω => legal_eventClades_laminar (hlegal ω)) hresolved hab hac hbc ha hb hc

end ExchangeableClades
