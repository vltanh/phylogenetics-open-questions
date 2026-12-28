import SymmetricTriples.Robustness

open scoped BigOperators

namespace SymmetricTriplesChallenge

open SymmetricTriples

theorem factors_positive {q a b : ℝ} (hq : 2 ≤ q) (hp : Params a b) :
    0 < sameFactor q a b ∧ 0 < cherryFactor q a b ∧
      0 < otherFactor q a b ∧ 0 < distinctFactor a b := by
  exact SymmetricTriples.factors_positive hq hp

theorem resolved_wrong_loses {q a b : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hp : Params a b) (hba : b < a)
    (hac : w.ac < w.ab) (hbc : w.bc < w.ab) :
    score q w .ac a b < score q w .ab a b ∧
      score q w .bc a b < score q w .ab a b := by
  exact SymmetricTriples.resolved_wrong_loses hq hp hba hac hbc

theorem balanced_score_derivative {q s : ℝ} (w : PatternData ℝ)
    (hq : 2 ≤ q) (hs : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun h : ℝ => score q w .ab (s + h) (s - 2 * h))
      (q * s * (2 * w.ab - w.ac - w.bc) / otherFactor q s s) 0 := by
  exact SymmetricTriples.balanced_score_derivative w hq hs hs1

theorem interior_star_improves {q s : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hs : 0 < s) (hs1 : s < 1)
    (hw : w.ac + w.bc < 2 * w.ab) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab s s < score q w .ab a b := by
  exact SymmetricTriples.interior_star_improves hq hs hs1 hw

theorem saturated_improves {q : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hw : mass w < q * (w.same + w.ab)) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab 0 0 < score q w .ab a b := by
  exact SymmetricTriples.saturated_improves hq hw

theorem log_maximum_topology {q a b : ℝ} {w : PatternData ℝ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q w) (hmax : IsLogMaximum q w c a b) :
    c = .ab ∧ b < a := by
  exact SymmetricTriples.log_maximum_topology hq hw hmax

theorem maximum_topology {q a b : ℝ} {n : PatternData ℕ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q (realData n))
    (hmax : IsMaximum q n c a b) : c = .ab ∧ b < a := by
  exact SymmetricTriples.maximum_topology hq hw hmax

theorem exists_maximum (q : ℝ) (n : PatternData ℕ) :
    ∃ c a b, IsMaximum q n c a b := by
  exact SymmetricTriples.exists_maximum q n

theorem pairwise_perturbation {q ε : ℝ} {p w : PatternData ℝ}
    (hq : 0 < q) (hw : mass w = 1)
    (hac : 2 * ε < pairAgreement p .ab - pairAgreement p .ac)
    (hbc : 2 * ε < pairAgreement p .ab - pairAgreement p .bc)
    (hsignal : q * ε < q * pairAgreement p .ab - 1)
    (herror : ∀ c, |pairAgreement w c - pairAgreement p c| ≤ ε) :
    FavoursAB q w := by
  exact SymmetricTriples.pairwise_perturbation hq hw hac hbc hsignal herror

theorem mixture_favours {ι : Type} [Fintype ι] {q : ℝ}
    (weight : ι → ℝ) (data : ι → PatternData ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hnonzero : ∃ i, 0 < weight i)
    (hdata : ∀ i, FavoursAB q (data i)) :
    FavoursAB q (mixture weight data) := by
  exact SymmetricTriples.mixture_favours weight data hweight hnonzero hdata

theorem pair_kernel_decreases {c r s t : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hst : s < t) :
    pairKernel c r t < pairKernel c r s := by
  exact SymmetricTriples.pair_kernel_decreases hc hr hst

theorem stationary_baseline {q : ℕ} (hq : 0 < q) (π : Fin q → ℝ)
    (hπ : ∑ i, π i = 1) : 1 / (q : ℝ) ≤ ∑ i, π i ^ 2 := by
  exact SymmetricTriples.stationary_baseline hq π hπ

theorem spectral_agreement_order {ι : Type} [Fintype ι] {base c s t : ℝ}
    (weight rate : ι → ℝ) (hc : 0 < c) (hst : s < t)
    (hw : ∀ i, 0 ≤ weight i) (hr : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) :
    base < spectralAgreement base c weight rate t ∧
      spectralAgreement base c weight rate t < spectralAgreement base c weight rate s := by
  exact SymmetricTriples.spectral_agreement_order weight rate hc hst hw hr hne

theorem spectral_certificate_favours {ι : Type} [Fintype ι]
    {q base c s t : ℝ} (weight rate : ι → ℝ) (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hc : 0 < c) (hst : s < t)
    (hweight : ∀ i, 0 ≤ weight i) (hrate : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = spectralAgreement base c weight rate s)
    (hac : pairAgreement w .ac = spectralAgreement base c weight rate t)
    (hbc : pairAgreement w .bc = spectralAgreement base c weight rate t) :
    FavoursAB q w := by
  exact SymmetricTriples.spectral_certificate_favours weight rate w hq hbase hc hst hweight hrate hne hmass hab hac hbc

theorem early_component_favours {q base early tail α : ℝ} (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hbt : base < tail)
    (het : tail < early) (hα : 0 < α) (hα1 : α ≤ 1) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = α * early + (1 - α) * tail)
    (hac : pairAgreement w .ac = tail) (hbc : pairAgreement w .bc = tail) :
    FavoursAB q w := by
  exact SymmetricTriples.early_component_favours w hq hbase hbt het hα hα1 hmass hab hac hbc

end SymmetricTriplesChallenge
