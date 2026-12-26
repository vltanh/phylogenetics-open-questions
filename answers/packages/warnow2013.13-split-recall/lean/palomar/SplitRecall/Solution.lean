module

public import SplitRecall.Main

open scoped Classical

public section

namespace SplitRecallChallenge

open SplitRecall

theorem central_split_family (r p h : ℕ) (hr : 0 < r) :
    (∀ bits : Fin r → Bool,
      centralSplits (p := p) (h := h) bits ⊆ fullSplits (p := p) (h := h) bits ∧
      (centralSplits (p := p) (h := h) bits).card = p + 1 ∧
      (fullSplits (p := p) (h := h) bits).card = splitBudget r p h) ∧
    (∀ x y : Fin r → Bool, x ≠ y →
      Disjoint (centralSplits (p := p) (h := h) x) (centralSplits (p := p) (h := h) y)) := by
  exact SplitRecallResult.central_split_family r p h hr

theorem report_packing (r p h : ℕ) (hr : 0 < r) (rho : ℝ)
    (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (report : Finset (Finset (Leaf r p h))) (hreport : report.card ≤ splitBudget r p h) :
    ((Finset.univ.filter fun bits : Fin r → Bool =>
        rho * splitBudget r p h ≤ (report ∩ fullSplits bits).card).card : ℝ) ≤
      2 / rho := by
  exact SplitRecallResult.report_packing r p h hr rho hρ hρ' hm report hreport

theorem cfn_entropy_contraction (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1) :
    stationary uniformBit (cfn theta) ∧
    contractsEntropy uniformBit (cfn theta) (theta ^ 2) := by
  exact SplitRecallResult.cfn_entropy_contraction theta ht ht'

theorem common_leaf_law {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (eta : ℝ) (hP : stationary pi P) (hη : 0 ≤ eta)
    (hcontract : contractsEntropy pi P eta) (r p h : ℕ) (hr : 0 < r) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * entropy pi * (2 * eta) ^ h := by
  exact SplitRecallResult.common_leaf_law pi P eta hP hη hcontract r p h hr

theorem hard_family_parameters (rho : ℝ) (hρ : 0 < rho) (hρ' : rho ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ 8 / rho ≤ (2 : ℝ) ^ r ∧
      ∀ n : ℕ, 16 * r / rho ≤ (n : ℝ) →
        ∃ p h : ℕ, n = p + 4 + 2 * r * 2 ^ h ∧
          ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2 ∧
          rho * n / (32 * r) ≤ (2 : ℝ) ^ h := by
  exact SplitRecallResult.hard_family_parameters rho hρ hρ'

theorem polynomial_recall_lower {A O : Type*} [Fintype A] [Fintype O]
    (pi : A → ℝ) (P : A → A → ℝ) (eta rho : ℝ) (hP : stationary pi P)
    (hη : 0 < 2 * eta) (hη' : 2 * eta < 1) (hπ : 0 < entropy pi)
    (hcontract : contractsEntropy pi P eta) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : (length : ℝ) * r * entropy pi * (2 * eta) ^ h ≤ 1 / 16)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  exact SplitRecallResult.polynomial_recall_lower pi P eta rho hP hη hη' hπ hcontract hρ hρ' r p h length hr hlarge hm hk E

theorem equal_input_contraction {A : Type*} [Fintype A] [DecidableEq A] (pi : A → ℝ)
    (hpi : validLaw pi) (hpos : ∀ a, 0 < pi a) (theta : ℝ)
    (ht : 0 ≤ theta) (ht' : theta ≤ 1) :
    stationary pi (equalInput pi theta) ∧
    contractsEntropy pi (equalInput pi theta) theta := by
  exact SplitRecallResult.equal_input_contraction pi hpi hpos theta ht ht'

theorem marker_score_bounds (r p h : ℕ) (theta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (j : Fin r) (bits : Fin r → Bool) :
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y) =
      (2 * theta) ^ h * theta ^ (j.val + 3 + if bits j then r + p else 0) ∧
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y ^ 2) ≤
      (2 : ℝ) ^ h * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) := by
  exact SplitRecallResult.marker_score_bounds r p h theta ht ht' j bits

theorem anchored_recovery (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (hδ : 0 < delta) (hδ' : delta < 1)
    (hk : 4 * r * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) ≤
      delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2 * (2 * theta ^ 2) ^ h) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  exact SplitRecallResult.anchored_recovery r p h length hr theta delta ht ht' hδ hδ' hk

theorem split_ball_count (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n - 3)
    (anchor : Fin n) (report : Finset (Finset (Fin n))) (hreport : report.card ≤ n - 3) :
    (Finset.univ.filter fun splits : Finset (Finset (Fin n)) =>
      binarySplitEncoding n anchor splits ∧ b ≤ (splits ∩ report).card).card ≤
        2 ^ (n - 3) * oddProduct (n - 3 - b) := by
  exact SplitRecallResult.split_ball_count n b hn hb anchor report hreport

theorem leafLaw_eq_graph {A : Type*} [Fintype A] {r p h : ℕ}
    (pi : A → ℝ) (P : A → A → ℝ) (bits : Fin r → Bool) (y : Leaf r p h → A) :
    leafLaw pi P bits y =
      ∑ x : Vertex r p h → A,
        if ∀ a, x (namedVertex bits a) = y a then
          pi (x root) * ∏ e ∈ edges r p h, P (x e.1) (x e.2) else 0 := by
  exact SplitRecallResult.leafLaw_eq_graph pi P bits y

theorem common_leaf_law_stem {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (eta : ℝ) (hP : stationary pi P) (hη : 0 ≤ eta)
    (hcontract : contractsEntropy pi P eta) (r p h : ℕ) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * min 1 eta * entropy pi * (2 * eta) ^ h := by
  exact SplitRecallResult.common_leaf_law_stem pi P eta hP hη hcontract r p h

theorem polynomial_recall_stem {A O : Type*} [Fintype A] [Fintype O]
    (pi : A → ℝ) (P : A → A → ℝ) (eta rho : ℝ) (hP : stationary pi P)
    (hη : 0 < 2 * eta) (hη' : 2 * eta < 1)
    (hcontract : contractsEntropy pi P eta) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : (length : ℝ) * r * eta * entropy pi * (2 * eta) ^ h ≤ 1 / 32)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  exact SplitRecallResult.polynomial_recall_stem pi P eta rho hP hη hη' hcontract hρ hρ' r p h length hr hlarge hm hk E

theorem cfn_entropy_remainder (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1)
    (w : Bool → ℝ) (hw : validLaw w) :
    relEntropy (fun y => ∑ x, w x * reversal uniformBit (cfn theta) x y) uniformBit ≤
      theta^2 * (relEntropy w uniformBit - ((1-theta^2)/12) * (relEntropy w uniformBit)^2) := by
  exact SplitRecallResult.cfn_entropy_remainder theta ht ht' w hw

theorem cfn_block_information (theta : ℝ) (ht : 0 < theta) (ht' : theta < 1)
    (h : ℕ) :
    (∑ x, uniformBit x *
        relEntropy (blockLaw (cfn theta) h x) (mix uniformBit (blockLaw (cfn theta) h))) *
      (1 + ((1-theta^2)/12) * ∑ i ∈ Finset.range h, (2*theta^2)^i) ≤ (2*theta^2)^h := by
  exact SplitRecallResult.cfn_block_information theta ht ht' h

theorem cfn_recall_lower {O : Type*} [Fintype O] (theta rho : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : 32 * (length : ℝ) * r * theta^2 * (2*theta^2)^h ≤
      1 + ((1-theta^2)/12) * ∑ i ∈ Finset.range h, (2*theta^2)^i)
    (E : Estimator Bool r p h length O) :
    ∃ bits : Fin r → Bool, success uniformBit (cfn theta) rho E bits ≤ 1 / 2 := by
  exact SplitRecallResult.cfn_recall_lower theta rho ht ht' hρ hρ' r p h length hr hlarge hm hk E

theorem critical_recall_lower {O : Type*} [Fintype O] (theta rho : ℝ)
    (ht : 0 < theta) (critical : 2*theta^2 = 1) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : 16 * (length : ℝ) * r ≤ 1 + (h : ℝ)/24)
    (E : Estimator Bool r p h length O) :
    ∃ bits : Fin r → Bool, success uniformBit (cfn theta) rho E bits ≤ 1 / 2 := by
  exact SplitRecallResult.critical_recall_lower theta rho ht critical hρ hρ' r p h length hr hlarge hm hk E

theorem marker_score_exact (r p h : ℕ) (theta : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (j : Fin r) (bits : Fin r → Bool) :
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y) =
      (2 * theta) ^ h * theta ^ (j.val + 3 + if bits j then r + p else 0) ∧
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y ^ 2) =
      (2 : ℝ) ^ h * (1 + theta ^ 2 * ∑ i ∈ Finset.range h, (2 * theta ^ 2)^i) := by
  exact SplitRecallResult.marker_score_exact r p h theta ht ht' j bits

theorem anchored_recovery_exact (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (hδ : 0 < delta)
    (hk : 4 * r * (1 + theta ^ 2 * ∑ i ∈ Finset.range h, (2 * theta ^ 2)^i) ≤
      delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2 * (2 * theta ^ 2) ^ h) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  exact SplitRecallResult.anchored_recovery_exact r p h length hr theta delta ht ht' hδ hk

theorem critical_recovery (r p h length : ℕ) (hr : 0 < r) (theta delta : ℝ)
    (ht : 0 < theta) (critical : 2*theta^2 = 1) (hδ : 0 < delta)
    (hk : 4 * r * (1 + (h : ℝ)/2) ≤ delta * length * (theta ^ (r + 2) * (1 - theta)) ^ 2) :
    ∃ E : Estimator Bool r p h length (Fin r → Bool),
      (∀ bits, E.report bits = fullSplits bits) ∧
      ∀ bits, 1 - delta ≤ success uniformBit (cfn theta) 1 E bits := by
  exact SplitRecallResult.critical_recovery r p h length hr theta delta ht critical hδ hk

theorem split_ball_choose (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n - 3)
    (anchor : Fin n) (report : Finset (Finset (Fin n))) (hreport : report.card ≤ n - 3) :
    (Finset.univ.filter fun splits : Finset (Finset (Fin n)) =>
      binarySplitEncoding n anchor splits ∧ b ≤ (splits ∩ report).card).card ≤
        (n - 3).choose b * oddProduct (n - 3 - b) := by
  exact SplitRecallResult.split_ball_choose n b hn hb anchor report hreport

theorem finite_report_bound {X O : Type*} [Fintype X] [Fintype O]
    (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n-3) (a : Fin n)
    (law : Finset (Finset (Fin n)) → X → ℝ)
    (valid : ∀ S, binarySplitEncoding n a S → validLaw (law S))
    (kernel : X → O → ℝ) (random : ∀ x, validLaw (kernel x))
    (report : O → Finset (Finset (Fin n))) (budget : ∀ o, (report o).card ≤ n-3) :
    (∑ S ∈ Finset.univ.filter (binarySplitEncoding n a),
      ∑ x, law S x * ∑ o, if b ≤ (S ∩ report o).card then kernel x o else 0)
      ≤ (Fintype.card X : ℝ) * (((n-3).choose b * oddProduct (n-3-b) : ℕ) : ℝ) := by
  exact SplitRecallResult.finite_report_bound n b hn hb a law valid kernel random report budget

end SplitRecallChallenge
