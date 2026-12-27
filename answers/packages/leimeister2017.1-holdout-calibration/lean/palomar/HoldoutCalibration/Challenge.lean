import Mathlib

namespace HoldoutCalibrationChallenge

open scoped BigOperators

def IsLaw {α : Type*} [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ (∑ x, P x) = 1

def eventMass {α : Type*} (E : Finset α) (P : α → ℝ) : ℝ :=
  ∑ x ∈ E, P x

def wordMass {α : Type*} (P : α → ℝ) (w : List α) : ℝ := (w.map P).prod

def keptMass {ζ : Type*} [Fintype ζ] (π : ℝ) (H keep : ζ → ℝ) : ℝ :=
  π * ∑ z, keep z * H z

def candidateMass {ζ α : Type*} (π : ℝ) (H B : ζ → ℝ)
    (P Q : α → ℝ) (z : ζ) (x y : α) : ℝ :=
  π * H z * P x * P y + (1 - π) * B z * Q x * Q y

def acceptedMass {ζ α : Type*} [Fintype ζ] (π : ℝ) (H B keep : ζ → ℝ)
    (P Q : α → ℝ) (x y : α) : ℝ :=
  ∑ z, keep z * candidateMass π H B P Q z x y

noncomputable def selectedJoint {ζ α : Type*} [Fintype ζ] (π : ℝ) (H B keep : ζ → ℝ)
    (P Q : α → ℝ) (x y : α) : ℝ :=
  acceptedMass π H B keep P Q x y /
    (keptMass π H keep + keptMass (1 - π) B keep)

noncomputable def joint {α : Type*} (h b : ℝ) (P Q : α → ℝ) (x y : α) : ℝ :=
  (h * P x * P y + b * Q x * Q y) / (h + b)

noncomputable def marginal (h b p q : ℝ) : ℝ := (h * p + b * q) / (h + b)

noncomputable def cross (h b p r q s : ℝ) : ℝ :=
  (h * p * r + b * q * s) / (h + b)

noncomputable def recover (mx ma c qa : ℝ) : ℝ := (c - qa * mx) / (ma - qa)

noncomputable def recoverWeight (ma ca qa : ℝ) : ℝ :=
  (ma - qa)^2 / (ca - 2 * qa * ma + qa^2)

def productBackground {α β : Type*} (μ : α → ℝ) (ν : β → ℝ) (x : α × β) : ℝ :=
  μ x.1 * ν x.2

def tableRow {α β : Type*} [Fintype β] (P : α × β → ℝ) (a : α) : ℝ :=
  ∑ b, P (a, b)

def tableCol {α β : Type*} [Fintype α] (P : α × β → ℝ) (b : β) : ℝ :=
  ∑ a, P (a, b)

noncomputable def observedTable {α β : Type*} (h b : ℝ) (P Q : α × β → ℝ) (x : α × β) : ℝ :=
  marginal h b (P x) (Q x)

def inferredProduct {α β : Type*} [Fintype α] [Fintype β]
    (M : α × β → ℝ) (x : α × β) : ℝ :=
  tableRow M x.1 * tableCol M x.2

abbrev DNA := Fin 4

noncomputable def dnaPairLaw (p : ℝ) (x : DNA × DNA) : ℝ :=
  if x.1 = x.2 then p / 4 else (1 - p) / 12

def matchPairs : Finset (DNA × DNA) :=
  Finset.univ.filter (fun x => x.1 = x.2)

def bernoulliWeight (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

noncomputable def leakedMass (x y : Bool) : ℝ :=
  if x = y then bernoulliWeight (1/2) x * bernoulliWeight (1/2) y else 0

noncomputable def leakedTotal : ℝ := ∑ x : Bool, ∑ y : Bool, leakedMass x y

noncomputable def leakedFirst : ℝ := (∑ y : Bool, leakedMass true y) / leakedTotal

noncomputable def leakedSecond : ℝ := (∑ x : Bool, leakedMass x true) / leakedTotal

noncomputable def leakedBoth : ℝ := leakedMass true true / leakedTotal

theorem word_mass_append_two {α : Type*} (P : α → ℝ) (z : List α) (x y : α) :
    wordMass P (z ++ [x, y]) = wordMass P z * P x * P y := by
  sorry

theorem literal_word_mixture {α : Type*} (π : ℝ) (P Q : α → ℝ)
    (z : List α) (x y : α) :
    π * wordMass P (z ++ [x, y]) + (1 - π) * wordMass Q (z ++ [x, y]) =
      candidateMass π (wordMass P) (wordMass Q) P Q z x y := by
  sorry

theorem accepted_mass_factorization {ζ α : Type*} [Fintype ζ]
    (π : ℝ) (H B keep : ζ → ℝ) (P Q : α → ℝ) (x y : α) :
    acceptedMass π H B keep P Q x y =
      keptMass π H keep * P x * P y +
      keptMass (1 - π) B keep * Q x * Q y := by
  sorry

theorem selected_joint_factorization {ζ α : Type*} [Fintype ζ]
    (π : ℝ) (H B keep : ζ → ℝ) (P Q : α → ℝ) (x y : α) :
    selectedJoint π H B keep P Q x y =
      joint (keptMass π H keep) (keptMass (1 - π) B keep) P Q x y := by
  sorry

theorem kept_mass_nonneg {ζ : Type*} [Fintype ζ]
    (π : ℝ) (H keep : ζ → ℝ) (hπ : 0 ≤ π)
    (hH : ∀ z, 0 ≤ H z) (hk : ∀ z, 0 ≤ keep z) :
    0 ≤ keptMass π H keep := by
  sorry

theorem rectangle_product {α : Type*} (E A : Finset α) (P R : α → ℝ) :
    (∑ x ∈ E, ∑ y ∈ A, P x * R y) = eventMass E P * eventMass A R := by
  sorry

theorem joint_event_formula {α : Type*} (E A : Finset α)
    (h b : ℝ) (P Q : α → ℝ) :
    (∑ x ∈ E, ∑ y ∈ A, joint h b P Q x y) =
      cross h b (eventMass E P) (eventMass A P)
        (eventMass E Q) (eventMass A Q) := by
  sorry

theorem marginal_event_formula {α : Type*} [Fintype α]
    (E : Finset α) (h b : ℝ) (P Q : α → ℝ)
    (hP : (∑ x, P x) = 1) (hQ : (∑ x, Q x) = 1) :
    (∑ x ∈ E, ∑ y, joint h b P Q x y) =
      marginal h b (eventMass E P) (eventMass E Q) := by
  sorry

theorem joint_row_formula {α : Type*} [Fintype α]
    (h b : ℝ) (P Q : α → ℝ) (x : α)
    (hP : (∑ y, P y) = 1) (hQ : (∑ y, Q y) = 1) :
    (∑ y, joint h b P Q x y) = marginal h b (P x) (Q x) := by
  sorry

theorem joint_total {α : Type*} [Fintype α]
    (h b : ℝ) (P Q : α → ℝ) (ht : h + b ≠ 0)
    (hP : (∑ x, P x) = 1) (hQ : (∑ x, Q x) = 1) :
    (∑ x, ∑ y, joint h b P Q x y) = 1 := by
  sorry

theorem joint_nonneg {α : Type*} (h b : ℝ) (P Q : α → ℝ)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (x y : α) : 0 ≤ joint h b P Q x y := by
  sorry

theorem joint_symmetric {α : Type*} (h b : ℝ) (P Q : α → ℝ) (x y : α) :
    joint h b P Q x y = joint h b P Q y x := by
  sorry

theorem marginal_contrast (h b p q : ℝ) (ht : h + b ≠ 0) :
    marginal h b p q - q = h * (p - q) / (h + b) := by
  sorry

theorem observable_contrast_iff (h b p q : ℝ) (ht : h + b ≠ 0) (hh : h ≠ 0) :
    marginal h b p q - q = 0 ↔ p - q = 0 := by
  sorry

theorem cross_contrast (h b p r q s : ℝ) (ht : h + b ≠ 0) :
    cross h b p r q s - s * marginal h b p q =
      p * (marginal h b r s - s) := by
  sorry

theorem recover_event (h b p r q s : ℝ) (ht : h + b ≠ 0)
    (hh : h ≠ 0) (hr : r - s ≠ 0) :
    recover (marginal h b p q) (marginal h b r s)
      (cross h b p r q s) s = p := by
  sorry

theorem centered_cross (h b p q : ℝ) (ht : h + b ≠ 0) :
    cross h b p p q q - 2 * q * marginal h b p q + q^2 =
      h * (p - q)^2 / (h + b) := by
  sorry

theorem recover_selected_weight (h b p q : ℝ) (ht : h + b ≠ 0)
    (hh : h ≠ 0) (hpq : p - q ≠ 0) :
    recoverWeight (marginal h b p q) (cross h b p p q q) q = h / (h + b) := by
  sorry

theorem informative_symbol {α : Type*} (P Q : α → ℝ) (hPQ : P ≠ Q) :
    ∃ x, P x - Q x ≠ 0 := by
  sorry

theorem singleton_recovery {α : Type*} (h b : ℝ) (P Q : α → ℝ)
    (a : α) (ht : h + b ≠ 0) (hh : h ≠ 0) (ha : P a - Q a ≠ 0) :
    ∀ x, recover (marginal h b (P x) (Q x))
      (marginal h b (P a) (Q a)) (joint h b P Q x a) (Q a) = P x := by
  sorry

theorem joint_identifies_law_and_weight {α : Type*} [Fintype α]
    (h b h' b' : ℝ) (P P' Q : α → ℝ)
    (ht : h + b ≠ 0) (ht' : h' + b' ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0)
    (hP : (∑ x, P x) = 1) (hP' : (∑ x, P' x) = 1) (hQ : (∑ x, Q x) = 1)
    (hPQ : P ≠ Q) (hj : ∀ x y, joint h b P Q x y = joint h' b' P' Q x y) :
    P = P' ∧ h / (h + b) = h' / (h' + b') := by
  sorry

theorem sum_marginal {α : Type*} [Fintype α] (h b : ℝ) (P Q : α → ℝ) :
    (∑ x, marginal h b (P x) (Q x)) = marginal h b (∑ x, P x) (∑ x, Q x) := by
  sorry

theorem marginal_common (h b p : ℝ) (ht : h + b ≠ 0) :
    marginal h b p p = p := by
  sorry

theorem product_background_row {α β : Type*} [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (hν : (∑ b, ν b) = 1) (a : α) :
    tableRow (productBackground μ ν) a = μ a := by
  sorry

theorem product_background_col {α β : Type*} [Fintype α]
    (μ : α → ℝ) (ν : β → ℝ) (hμ : (∑ a, μ a) = 1) (b : β) :
    tableCol (productBackground μ ν) b = ν b := by
  sorry

theorem observed_common_row {α β : Type*} [Fintype β]
    (h b : ℝ) (P Q : α × β → ℝ) (μ : α → ℝ) (ht : h + b ≠ 0)
    (hP : ∀ a, tableRow P a = μ a) (hQ : ∀ a, tableRow Q a = μ a) (a : α) :
    tableRow (observedTable h b P Q) a = μ a := by
  sorry

theorem observed_common_col {α β : Type*} [Fintype α]
    (h b : ℝ) (P Q : α × β → ℝ) (ν : β → ℝ) (ht : h + b ≠ 0)
    (hP : ∀ a, tableCol P a = ν a) (hQ : ∀ a, tableCol Q a = ν a) (a : β) :
    tableCol (observedTable h b P Q) a = ν a := by
  sorry

theorem infer_product_background {α β : Type*} [Fintype α] [Fintype β]
    (h b : ℝ) (P : α × β → ℝ) (μ : α → ℝ) (ν : β → ℝ)
    (ht : h + b ≠ 0) (hμ : (∑ a, μ a) = 1) (hν : (∑ a, ν a) = 1)
    (hrow : ∀ a, tableRow P a = μ a) (hcol : ∀ b, tableCol P b = ν b)
    (x : α × β) :
    inferredProduct (observedTable h b P (productBackground μ ν)) x = productBackground μ ν x := by
  sorry

theorem recover_inferred_product_background {α β : Type*} [Fintype α] [Fintype β]
    (h b : ℝ) (P : α × β → ℝ) (μ : α → ℝ) (ν : β → ℝ)
    (ht : h + b ≠ 0) (hh : h ≠ 0) (hμ : (∑ a, μ a) = 1) (hν : (∑ a, ν a) = 1)
    (hrow : ∀ a, tableRow P a = μ a) (hcol : ∀ b, tableCol P b = ν b)
    (a x : α × β) (ha : P a - productBackground μ ν a ≠ 0) :
    recover (observedTable h b P (productBackground μ ν) x)
      (observedTable h b P (productBackground μ ν) a)
      (joint h b P (productBackground μ ν) x a)
      (inferredProduct (observedTable h b P (productBackground μ ν)) a) = P x := by
  sorry

theorem perturbation_identity (mx ma c qa p hx ha hc : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0) :
    recover hx ha hc qa - p =
      ((hc - c) - qa * (hx - mx) - p * (ha - ma)) / (ha - qa) := by
  sorry

theorem perturbation_bound (mx ma c qa p hx ha hc ex ea ec : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0)
    (hxe : |hx - mx| ≤ ex) (hae : |ha - ma| ≤ ea) (hce : |hc - c| ≤ ec) :
    |recover hx ha hc qa - p| ≤
      (ec + |qa| * ex + |p| * ea) / |ha - qa| := by
  sorry

theorem uniform_perturbation_bound (mx ma c qa p hx ha hc ε : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0)
    (hxe : |hx - mx| ≤ ε) (hae : |ha - ma| ≤ ε) (hce : |hc - c| ≤ ε)
    (he : 0 ≤ ε) (hq0 : 0 ≤ qa) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |recover hx ha hc qa - p| ≤ (2 + qa) * ε / |ha - qa| := by
  sorry

theorem background_perturbation_identity (mx ma c qa p hx ha hc hq : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - hq ≠ 0) :
    recover hx ha hc hq - p =
      ((hc - c) - qa * (hx - mx) - p * (ha - ma) + (hq - qa) * (p - hx)) /
        (ha - hq) := by
  sorry

theorem background_perturbation_bound (mx ma c qa p hx ha hc hq ε η : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - hq ≠ 0)
    (hxe : |hx - mx| ≤ ε) (hae : |ha - ma| ≤ ε) (hce : |hc - c| ≤ ε)
    (hqe : |hq - qa| ≤ η) (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hq0 : 0 ≤ qa) (hq1 : qa ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ hx) (hx1 : hx ≤ 1) :
    |recover hx ha hc hq - p| ≤ (3 * ε + η) / |ha - hq| := by
  sorry

theorem product_cell_error_bound (u v hu hv ε : ℝ)
    (hue : |hu - u| ≤ ε) (hve : |hv - v| ≤ ε) (he : 0 ≤ ε)
    (hhu0 : 0 ≤ hu) (hhu1 : hu ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |hu * hv - u * v| ≤ 2 * ε := by
  sorry

theorem finite_event_error_bound {α : Type*} (E : Finset α) (P Q : α → ℝ)
    (ε : ℝ) (he : ∀ x ∈ E, |P x - Q x| ≤ ε) :
    |eventMass E P - eventMass E Q| ≤ E.card * ε := by
  sorry

theorem dna_pair_total (p : ℝ) : (∑ x : DNA × DNA, dnaPairLaw p x) = 1 := by
  sorry

theorem dna_pair_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : DNA × DNA) : 0 ≤ dnaPairLaw p x := by
  sorry

theorem dna_match_mass (p : ℝ) : eventMass matchPairs (dnaPairLaw p) = p := by
  sorry

theorem dna_background_uniform (x : DNA × DNA) :
    dnaPairLaw (1/4) x = 1/16 := by
  sorry

theorem one_probe_ambiguity :
    marginal 1 1 (3/4) (1/4) = marginal 1 0 (1/2) (1/4) ∧
    (3/4 : ℝ) ≠ 1/2 ∧
    cross 1 1 (3/4) (3/4) (1/4) (1/4) ≠
      cross 1 0 (1/2) (1/2) (1/4) (1/4) := by
  sorry

theorem one_probe_joint_values :
    cross 1 1 (3/4) (3/4) (1/4) (1/4) = (5/16 : ℝ) ∧
      cross 1 0 (1/2) (1/2) (1/4) (1/4) = (1/4 : ℝ) := by
  sorry

theorem full_dna_one_probe_ambiguity (x : DNA × DNA) :
    marginal 1 1 (dnaPairLaw (3/4) x) (dnaPairLaw (1/4) x) =
      marginal 1 0 (dnaPairLaw (1/2) x) (dnaPairLaw (1/4) x) := by
  sorry

theorem no_signal_joint {α : Type*} (b : ℝ) (P Q : α → ℝ)
    (hb : b ≠ 0) (x y : α) : joint 0 b P Q x y = Q x * Q y := by
  sorry

theorem identical_laws_joint {α : Type*} (h b : ℝ) (Q : α → ℝ)
    (ht : h + b ≠ 0) (x y : α) : joint h b Q Q x y = Q x * Q y := by
  sorry

theorem leaked_selector_counterexample :
    recover (1/2) (1/2) (1/2) (1/4) = (3/2 : ℝ) ∧ (1 : ℝ) < 3/2 := by
  sorry

theorem literal_leaked_selector :
    leakedTotal = (1/2 : ℝ) ∧ leakedFirst = 1/2 ∧ leakedSecond = 1/2 ∧
      leakedBoth = 1/2 ∧ recover leakedFirst leakedSecond leakedBoth (1/4) = 3/2 := by
  sorry

end HoldoutCalibrationChallenge
