module

public import ExchangeableClades.Main

@[expose] public section

noncomputable section
open scoped BigOperators
open ExchangeableClades

namespace ExchangeableCladesChallenge

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem weightedScore_equivariant [Fintype α] [Fintype β] {r : ℕ}
    (e : α ≃ β) (s : Schedule α r) (a b : α) :
    weightedScore (renameSchedule e s) (e a) (e b) = weightedScore s a b := by
  exact ExchangeableClades.weightedScore_equivariant e s a b

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem continuation_is_actual_clade_count [Fintype β] {r : ℕ}
    {s : Schedule β r} {h : History β r} (hh : Legal s h)
    {desc : β → Block α} (hd : DisjointDescendants desc)
    (hne : ∀ i, (desc i).Nonempty) (past : Forest α)
    (hpast : ∀ C ∈ past, ∃ k, C ⊆ desc k)
    {i j : β} {a b : α} (hij : i ≠ j) (ha : a ∈ desc i) (hb : b ∈ desc j) :
    eventScore h i j =
      (sharedClades (past ∪ (eventClades h).image (expand desc)) a b : ℝ) := by
  exact ExchangeableClades.continuation_is_actual_clade_count hh hd hne past hpast hij ha hb

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem clade_marginals_determine_scores [Fintype α] {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (H : Ω → Forest α) (a b : α) :
    (∑ ω, p ω * (sharedClades (H ω) a b : ℝ)) =
      ∑ C : Block α, if a ∈ C ∧ b ∈ C then cladeProbability p H C else 0 := by
  exact ExchangeableClades.clade_marginals_determine_scores p H a b

end

section
variable {α β Ω Ξ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype β] [Fintype Ω] [Fintype Ξ] {r : ℕ}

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
  exact ExchangeableClades.cut_gap p H q s tag hp hH hresolved hab hac hbc ha hb hc

end

section
variable {α β Ω Ξ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype β] [Fintype Ω] [Fintype Ξ] {r : ℕ}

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
  exact ExchangeableClades.legal_cut_recovers_triple p resolvedSchedule resolvedHistory q s tag hp hpositive hlegal hresolved hab hac hbc ha hb hc

end

section

theorem lambdaFunctional_tagged_pair_rate {α : Type*} [DecidableEq α]
    (F : Finset α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    (∑ j ∈ Finset.range (F.card - 2 + 1),
      (((F.powersetCard (j + 2)).filter
        (fun I => ({a, b} : Finset α) ⊆ I)).card : ℝ) *
        lambdaFunctionalRate L (F.card - 2) j) = L 1 := by
  exact ExchangeableClades.lambdaFunctional_tagged_pair_rate F ha hb hab L

end

end ExchangeableCladesChallenge
