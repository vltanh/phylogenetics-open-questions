import Mathlib

noncomputable section

open scoped BigOperators

/-!
Definitions for the equal-rates clock-triple model.  The four polynomials are
q^3 times the probability of one *individual* pattern in each equality class.
Counts/weights aggregate all individual patterns in that class.
-/

namespace SymmetricTriples

structure PatternData (α : Type) where
  same : α
  ab : α
  ac : α
  bc : α
  distinct : α
  deriving Repr

inductive Cherry where
  | ab | ac | bc
  deriving DecidableEq, Fintype, Repr

def orient {α : Type} (w : PatternData α) : Cherry → PatternData α
  | .ab => w
  | .ac => ⟨w.same, w.ac, w.ab, w.bc, w.distinct⟩
  | .bc => ⟨w.same, w.bc, w.ac, w.ab, w.distinct⟩

def realData (n : PatternData ℕ) : PatternData ℝ :=
  ⟨n.same, n.ab, n.ac, n.bc, n.distinct⟩

def mass (w : PatternData ℝ) : ℝ :=
  w.same + w.ab + w.ac + w.bc + w.distinct

def sameFactor (q a b : ℝ) : ℝ :=
  1 + (q - 1) * (a ^ 2 + 2 * a * b) + (q - 1) * (q - 2) * a ^ 2 * b

def cherryFactor (q a b : ℝ) : ℝ :=
  1 + (q - 1) * a ^ 2 - 2 * a * b - (q - 2) * a ^ 2 * b

def otherFactor (q a b : ℝ) : ℝ :=
  1 - a ^ 2 + (q - 2) * a * b - (q - 2) * a ^ 2 * b

def distinctFactor (a b : ℝ) : ℝ :=
  1 - a ^ 2 - 2 * a * b + 2 * a ^ 2 * b

def Params (a b : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a < 1

def ClosedParams (a b : ℝ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a ≤ 1

def score (q : ℝ) (w : PatternData ℝ) (c : Cherry) (a b : ℝ) : ℝ :=
  let v := orient w c
  v.same * Real.log (sameFactor q a b) +
    v.ab * Real.log (cherryFactor q a b) +
    (v.ac + v.bc) * Real.log (otherFactor q a b) +
    v.distinct * Real.log (distinctFactor a b)

def likelihood (q : ℝ) (n : PatternData ℕ) (c : Cherry) (a b : ℝ) : ℝ :=
  let v := orient n c
  sameFactor q a b ^ v.same * cherryFactor q a b ^ v.ab *
    otherFactor q a b ^ (v.ac + v.bc) * distinctFactor a b ^ v.distinct

def IsLogMaximum (q : ℝ) (w : PatternData ℝ) (c : Cherry) (a b : ℝ) : Prop :=
  Params a b ∧ ∀ d x y, Params x y → score q w d x y ≤ score q w c a b

def IsMaximum (q : ℝ) (n : PatternData ℕ) (c : Cherry) (a b : ℝ) : Prop :=
  ClosedParams a b ∧
    ∀ d x y, ClosedParams x y → likelihood q n d x y ≤ likelihood q n c a b

def PositivePairCounts (n : PatternData ℕ) : Prop := 0 < n.ab ∧ 0 < n.ac ∧ 0 < n.bc

def FavoursAB (q : ℝ) (w : PatternData ℝ) : Prop :=
  w.ac < w.ab ∧ w.bc < w.ab ∧ mass w < q * (w.same + w.ab)

def pairAgreement (w : PatternData ℝ) : Cherry → ℝ
  | .ab => w.same + w.ab
  | .ac => w.same + w.ac
  | .bc => w.same + w.bc

/-- Pair coalescence rate `c`, pair decay parameter `r`, and species divergence time `t`. -/
def pairKernel (c r t : ℝ) : ℝ := Real.exp (-r * t) * c / (c + r)

def mixture {ι : Type} [Fintype ι] (weight : ι → ℝ)
    (data : ι → PatternData ℝ) : PatternData ℝ :=
  ⟨∑ i, weight i * (data i).same, ∑ i, weight i * (data i).ab,
    ∑ i, weight i * (data i).ac, ∑ i, weight i * (data i).bc,
    ∑ i, weight i * (data i).distinct⟩

def spectralAgreement {ι : Type} [Fintype ι] (base c : ℝ)
    (weight rate : ι → ℝ) (t : ℝ) : ℝ :=
  base + ∑ i, weight i * pairKernel c (rate i) t

end SymmetricTriples

end

open scoped BigOperators

namespace SymmetricTriplesChallenge

open SymmetricTriples

theorem factors_positive {q a b : ℝ} (hq : 2 ≤ q) (hp : Params a b) :
    0 < sameFactor q a b ∧ 0 < cherryFactor q a b ∧
      0 < otherFactor q a b ∧ 0 < distinctFactor a b := by
  sorry

theorem resolved_wrong_loses {q a b : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hp : Params a b) (hba : b < a)
    (hac : w.ac < w.ab) (hbc : w.bc < w.ab) :
    score q w .ac a b < score q w .ab a b ∧
      score q w .bc a b < score q w .ab a b := by
  sorry

theorem balanced_score_derivative {q s : ℝ} (w : PatternData ℝ)
    (hq : 2 ≤ q) (hs : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun h : ℝ => score q w .ab (s + h) (s - 2 * h))
      (q * s * (2 * w.ab - w.ac - w.bc) / otherFactor q s s) 0 := by
  sorry

theorem interior_star_improves {q s : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hs : 0 < s) (hs1 : s < 1)
    (hw : w.ac + w.bc < 2 * w.ab) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab s s < score q w .ab a b := by
  sorry

theorem saturated_improves {q : ℝ} {w : PatternData ℝ}
    (hq : 2 ≤ q) (hw : mass w < q * (w.same + w.ab)) :
    ∃ a b, Params a b ∧ b < a ∧ score q w .ab 0 0 < score q w .ab a b := by
  sorry

theorem log_maximum_topology {q a b : ℝ} {w : PatternData ℝ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q w) (hmax : IsLogMaximum q w c a b) :
    c = .ab ∧ b < a := by
  sorry

theorem maximum_topology {q a b : ℝ} {n : PatternData ℕ} {c : Cherry}
    (hq : 2 ≤ q) (hw : FavoursAB q (realData n))
    (hmax : IsMaximum q n c a b) : c = .ab ∧ b < a := by
  sorry

theorem exists_maximum (q : ℝ) (n : PatternData ℕ) :
    ∃ c a b, IsMaximum q n c a b := by
  sorry

theorem pairwise_perturbation {q ε : ℝ} {p w : PatternData ℝ}
    (hq : 0 < q) (hw : mass w = 1)
    (hac : 2 * ε < pairAgreement p .ab - pairAgreement p .ac)
    (hbc : 2 * ε < pairAgreement p .ab - pairAgreement p .bc)
    (hsignal : q * ε < q * pairAgreement p .ab - 1)
    (herror : ∀ c, |pairAgreement w c - pairAgreement p c| ≤ ε) :
    FavoursAB q w := by
  sorry

theorem mixture_favours {ι : Type} [Fintype ι] {q : ℝ}
    (weight : ι → ℝ) (data : ι → PatternData ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hnonzero : ∃ i, 0 < weight i)
    (hdata : ∀ i, FavoursAB q (data i)) :
    FavoursAB q (mixture weight data) := by
  sorry

theorem pair_kernel_decreases {c r s t : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hst : s < t) :
    pairKernel c r t < pairKernel c r s := by
  sorry

theorem stationary_baseline {q : ℕ} (hq : 0 < q) (π : Fin q → ℝ)
    (hπ : ∑ i, π i = 1) : 1 / (q : ℝ) ≤ ∑ i, π i ^ 2 := by
  sorry

theorem spectral_agreement_order {ι : Type} [Fintype ι] {base c s t : ℝ}
    (weight rate : ι → ℝ) (hc : 0 < c) (hst : s < t)
    (hw : ∀ i, 0 ≤ weight i) (hr : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) :
    base < spectralAgreement base c weight rate t ∧
      spectralAgreement base c weight rate t < spectralAgreement base c weight rate s := by
  sorry

theorem spectral_certificate_favours {ι : Type} [Fintype ι]
    {q base c s t : ℝ} (weight rate : ι → ℝ) (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hc : 0 < c) (hst : s < t)
    (hweight : ∀ i, 0 ≤ weight i) (hrate : ∀ i, 0 < rate i)
    (hne : ∃ i, 0 < weight i) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = spectralAgreement base c weight rate s)
    (hac : pairAgreement w .ac = spectralAgreement base c weight rate t)
    (hbc : pairAgreement w .bc = spectralAgreement base c weight rate t) :
    FavoursAB q w := by
  sorry

theorem early_component_favours {q base early tail α : ℝ} (w : PatternData ℝ)
    (hq : 0 < q) (hbase : 1 ≤ q * base) (hbt : base < tail)
    (het : tail < early) (hα : 0 < α) (hα1 : α ≤ 1) (hmass : mass w = 1)
    (hab : pairAgreement w .ab = α * early + (1 - α) * tail)
    (hac : pairAgreement w .ac = tail) (hbc : pairAgreement w .bc = tail) :
    FavoursAB q w := by
  sorry

end SymmetricTriplesChallenge
