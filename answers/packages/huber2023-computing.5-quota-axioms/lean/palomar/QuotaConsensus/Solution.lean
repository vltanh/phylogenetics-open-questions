module

public import QuotaConsensus.Sharp

@[expose] public section

namespace QuotaConsensusChallenge
open QuotaConsensus

theorem universal_iff {p q : ℚ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Universal p q ↔ (1 / 2 ≤ p ∧ 2 / 3 ≤ q ∧ p ≤ q) := by
  exact QuotaConsensus.universal_iff hp0 hq0 hp1 hq1

theorem consensus_compatible {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hpq : p ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (consensus P w p q) := by
  exact QuotaConsensus.consensus_compatible hw hP hp hq hpq hp1 hq1

theorem canonical_repairs {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    let F := consensus P w p q
    Compatible (complete F) ∧ Compatible (prune F) ∧
    F ⊆ complete F ∧ prune F ⊆ F ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  exact QuotaConsensus.canonical_repairs hw hP hp hq hp1 hq1

theorem published_lemma_counterexample :
    ¬Compatible (consensus distinctProfile quarters (3 / 4) (2 / 3)) := by
  exact QuotaConsensus.published_lemma_counterexample

theorem distinctProfile_ok : ∀ i, Compatible (distinctProfile i) := by
  exact QuotaConsensus.distinctProfile_ok

theorem distinctProfile_injective : Function.Injective distinctProfile := by
  exact QuotaConsensus.distinctProfile_injective

theorem quarters_ok : Weights quarters := by
  exact QuotaConsensus.quarters_ok

end QuotaConsensusChallenge
