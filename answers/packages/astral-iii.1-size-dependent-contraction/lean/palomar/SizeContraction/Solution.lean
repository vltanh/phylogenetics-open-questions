import SizeContraction.Main

namespace SizeContractionChallenge
open SizeContraction

theorem quartet_count : quartetMasks.card = 15 := by
  apply SizeContraction.quartet_count <;> assumption

theorem score_le_fifteen (S G : SplitTree) : score S G ≤ 15 := by
  apply SizeContraction.score_le_fifteen <;> assumption

theorem arbitrary_score_gap_lower (S R G : SplitTree) :
    (-15 : ℝ) ≤ (score R G : ℝ) - score S G := by
  apply SizeContraction.arbitrary_score_gap_lower <;> assumption

theorem literal_gap_table : ∀ (g : Fin 3) (mask : Fin 8),
    gap g mask = if mask.val.testBit 2 then
      (if g = 0 then -4 else if g = 1 then 4 else 0) else 0 := by
  apply SizeContraction.literal_gap_table <;> assumption

theorem kingman_history_counts : ∀ (s : Fin 2) (l r : Bool) (g : Fin 3),
    historyCount s l r g =
      if l = false ∧ r = false then 6
      else if g.val = s.val then (if l = true ∧ r = true then 1 else 3) else 0 := by
  apply SizeContraction.kingman_history_counts <;> assumption

theorem kingman_history_totals : ∀ (s : Fin 2) (l r : Bool),
    historyTotal s l r = if l = false ∧ r = false then 18
      else if l = true ∧ r = true then 1 else 3 := by
  apply SizeContraction.kingman_history_totals <;> assumption

theorem root_histories_exhaustive : ∀ (s : Fin 2) (l r : Bool),
    historyCount s l r 0 + historyCount s l r 1 + historyCount s l r 2 =
      historyTotal s l r := by
  apply SizeContraction.root_histories_exhaustive <;> assumption

theorem protected_mass_zero (z w : ℝ) (g : Fin 3) :
    protectedMass 0 z w g = if g = 0 then 1-2*z*w/3 else z*w/3 := by
  apply SizeContraction.protected_mass_zero <;> assumption

theorem protected_mass_one (z w : ℝ) (g : Fin 3) :
    protectedMass 1 z w g = if g = 1 then 1-2*z*w/3 else z*w/3 := by
  apply SizeContraction.protected_mass_one <;> assumption

theorem protected_gain_zero (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 0 z w K = gainFormula p q (z*w) := by
  apply SizeContraction.protected_gain_zero <;> assumption

theorem protected_gain_one (z w p q : ℝ) (K : Fin 3 → Fin 8 → ℝ)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q) :
    protectedGain 1 z w K = gainFormula q p (z*w) := by
  apply SizeContraction.protected_gain_one <;> assumption

theorem selected_survival_range (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 := by
  apply SizeContraction.selected_survival_range <;> assumption

theorem selected_gain (m M : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    gainFormula m M (selectedSurvival m M) = 2*(M-m)/3 := by
  apply SizeContraction.selected_gain <;> assumption

theorem positive_survival_factorization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < leftSurvival u ∧ leftSurvival u < 1 ∧
    0 < rightSurvival u ∧ rightSurvival u < 1 ∧
    leftSurvival u * rightSurvival u = u := by
  apply SizeContraction.positive_survival_factorization <;> assumption

theorem finite_positive_branches (u epsilon : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (he0 : 0 < epsilon) (he1 : epsilon < 1) :
    ∃ t r L : ℝ, 0 < t ∧ 0 < r ∧ 0 < L ∧
      Real.exp (-t) = leftSurvival u ∧ Real.exp (-r) = rightSurvival u ∧
      Real.exp (-L) = epsilon ∧ Real.exp (-t)*Real.exp (-r) = u := by
  apply SizeContraction.finite_positive_branches <;> assumption

theorem finite_gain_bound (delta b : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hb : -15 ≤ b) :
    delta/2 < finiteGain (delta/1000) (2*delta/3) b := by
  apply SizeContraction.finite_gain_bound <;> assumption

theorem deterministic_finite_gap (b : ℝ) (hb : -15 ≤ b) :
    (3/10 : ℝ) < finiteGain (1/1000) (1/3) b := by
  apply SizeContraction.deterministic_finite_gap <;> assumption

theorem deterministic_protected_gap : gainFormula 0 1 (1/4) = (1/3 : ℝ) := by
  apply SizeContraction.deterministic_protected_gap <;> assumption

theorem unequal_marginals_witness (m M b : ℝ) (hm : 0 ≤ m) (hlt : m < M)
    (hM : M ≤ 1) (hb : -15 ≤ b) :
    0 < selectedSurvival m M ∧ selectedSurvival m M < 1 ∧
    0 < (M-m)/1000 ∧ (M-m)/1000 < 1 ∧
    (M-m)/2 < finiteGain ((M-m)/1000)
      (gainFormula m M (selectedSurvival m M)) b := by
  apply SizeContraction.unequal_marginals_witness <;> assumption

theorem finite_model_witness_zero {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival p q)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (q-p)/2 < modelGain 0 z w ((q-p)/1000) K mu G := by
  apply SizeContraction.finite_model_witness_zero <;> assumption

theorem finite_model_witness_one {Ω : Type*} [Fintype Ω]
    (p q z w : ℝ) (K : Fin 3 → Fin 8 → ℝ) (mu : Ω → ℝ) (G : Ω → SplitTree)
    (hq0 : 0 ≤ q) (hqp : q < p) (hp1 : p ≤ 1)
    (hp : centralMass (K 0) = p) (hq : centralMass (K 1) = q)
    (hzw : z*w = selectedSurvival q p)
    (hmu : ∀ i, 0 ≤ mu i) (hnorm : ∑ i, mu i = 1) :
    (p-q)/2 < modelGain 1 z w ((p-q)/1000) K mu G := by
  apply SizeContraction.finite_model_witness_one <;> assumption

theorem positive_gap_stable (population empirical : ℝ) (hp : 0 < population)
    (he : |empirical-population| < population/2) : 0 < empirical := by
  apply SizeContraction.positive_gap_stable <;> assumption

end SizeContractionChallenge
