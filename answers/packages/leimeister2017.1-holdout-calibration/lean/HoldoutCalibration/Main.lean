import HoldoutCalibration.Defs

namespace HoldoutCalibration

open scoped BigOperators

/-! Theorem 1: selection is marginalized from the literal finite product experiment. -/

theorem word_mass_append_two {α : Type*} (P : α → ℝ) (z : List α) (x y : α) :
    wordMass P (z ++ [x, y]) = wordMass P z * P x * P y := by
  simp only [wordMass, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem literal_word_mixture {α : Type*} (π : ℝ) (P Q : α → ℝ)
    (z : List α) (x y : α) :
    π * wordMass P (z ++ [x, y]) + (1 - π) * wordMass Q (z ++ [x, y]) =
      candidateMass π (wordMass P) (wordMass Q) P Q z x y := by
  rw [word_mass_append_two, word_mass_append_two]
  unfold candidateMass
  ring

theorem accepted_mass_factorization {ζ α : Type*} [Fintype ζ]
    (π : ℝ) (H B keep : ζ → ℝ) (P Q : α → ℝ) (x y : α) :
    acceptedMass π H B keep P Q x y =
      keptMass π H keep * P x * P y +
      keptMass (1 - π) B keep * Q x * Q y := by
  have hH : (∑ z, keep z * (π * H z * P x * P y)) =
      (π * ∑ z, keep z * H z) * P x * P y := by
    calc
      _ = ∑ z, (keep z * H z) * (π * P x * P y) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = (π * ∑ z, keep z * H z) * P x * P y := by
        rw [← Finset.sum_mul]
        ring
  have hB : (∑ z, keep z * ((1 - π) * B z * Q x * Q y)) =
      ((1 - π) * ∑ z, keep z * B z) * Q x * Q y := by
    calc
      _ = ∑ z, (keep z * B z) * ((1 - π) * Q x * Q y) := by
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = ((1 - π) * ∑ z, keep z * B z) * Q x * Q y := by
        rw [← Finset.sum_mul]
        ring
  unfold acceptedMass candidateMass
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, hH, hB]
  rfl

theorem selected_joint_factorization {ζ α : Type*} [Fintype ζ]
    (π : ℝ) (H B keep : ζ → ℝ) (P Q : α → ℝ) (x y : α) :
    selectedJoint π H B keep P Q x y =
      joint (keptMass π H keep) (keptMass (1 - π) B keep) P Q x y := by
  unfold selectedJoint joint
  rw [accepted_mass_factorization]

theorem kept_mass_nonneg {ζ : Type*} [Fintype ζ]
    (π : ℝ) (H keep : ζ → ℝ) (hπ : 0 ≤ π)
    (hH : ∀ z, 0 ≤ H z) (hk : ∀ z, 0 ≤ keep z) :
    0 ≤ keptMass π H keep := by
  exact mul_nonneg hπ (Finset.sum_nonneg (fun z hz => mul_nonneg (hk z) (hH z)))

/-! Explicit finite summation, used for any alphabet and any probe event. -/

theorem rectangle_product {α : Type*} (E A : Finset α) (P R : α → ℝ) :
    (∑ x ∈ E, ∑ y ∈ A, P x * R y) = eventMass E P * eventMass A R := by
  unfold eventMass
  symm
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem joint_event_formula {α : Type*} (E A : Finset α)
    (h b : ℝ) (P Q : α → ℝ) :
    (∑ x ∈ E, ∑ y ∈ A, joint h b P Q x y) =
      cross h b (eventMass E P) (eventMass A P)
        (eventMass E Q) (eventMass A Q) := by
  have hp : (∑ x ∈ E, ∑ y ∈ A, h * P x * P y) =
      h * eventMass E P * eventMass A P := by
    calc
      _ = ∑ x ∈ E, ∑ y ∈ A, (h * P x) * P y := rfl
      _ = eventMass E (fun x => h * P x) * eventMass A P :=
        rectangle_product E A (fun x => h * P x) P
      _ = h * eventMass E P * eventMass A P := by
        unfold eventMass
        rw [← Finset.mul_sum]
  have hq : (∑ x ∈ E, ∑ y ∈ A, b * Q x * Q y) =
      b * eventMass E Q * eventMass A Q := by
    calc
      _ = ∑ x ∈ E, ∑ y ∈ A, (b * Q x) * Q y := rfl
      _ = eventMass E (fun x => b * Q x) * eventMass A Q :=
        rectangle_product E A (fun x => b * Q x) Q
      _ = b * eventMass E Q * eventMass A Q := by
        unfold eventMass
        rw [← Finset.mul_sum]
  unfold joint cross
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hp, hq]

theorem marginal_event_formula {α : Type*} [Fintype α]
    (E : Finset α) (h b : ℝ) (P Q : α → ℝ)
    (hP : (∑ x, P x) = 1) (hQ : (∑ x, Q x) = 1) :
    (∑ x ∈ E, ∑ y, joint h b P Q x y) =
      marginal h b (eventMass E P) (eventMass E Q) := by
  rw [joint_event_formula]
  simp only [eventMass, hP, hQ, cross, marginal, mul_one]

theorem joint_row_formula {α : Type*} [Fintype α]
    (h b : ℝ) (P Q : α → ℝ) (x : α)
    (hP : (∑ y, P y) = 1) (hQ : (∑ y, Q y) = 1) :
    (∑ y, joint h b P Q x y) = marginal h b (P x) (Q x) := by
  unfold joint marginal
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, mul_one]

theorem joint_total {α : Type*} [Fintype α]
    (h b : ℝ) (P Q : α → ℝ) (ht : h + b ≠ 0)
    (hP : (∑ x, P x) = 1) (hQ : (∑ x, Q x) = 1) :
    (∑ x, ∑ y, joint h b P Q x y) = 1 := by
  rw [joint_event_formula]
  simp only [eventMass, hP, hQ, cross, mul_one]
  exact div_self ht

theorem joint_nonneg {α : Type*} (h b : ℝ) (P Q : α → ℝ)
    (hh : 0 ≤ h) (hb : 0 ≤ b) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (x y : α) : 0 ≤ joint h b P Q x y := by
  unfold joint
  exact div_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hh (hP x)) (hP y))
      (mul_nonneg (mul_nonneg hb (hQ x)) (hQ y))) (add_nonneg hh hb)

theorem joint_symmetric {α : Type*} (h b : ℝ) (P Q : α → ℝ) (x y : α) :
    joint h b P Q x y = joint h b P Q y x := by
  unfold joint
  congr 1
  ring

/-! Theorem 2: exact known-background inversion; no parametric model for P. -/

theorem marginal_contrast (h b p q : ℝ) (ht : h + b ≠ 0) :
    marginal h b p q - q = h * (p - q) / (h + b) := by
  unfold marginal
  field_simp [ht] <;> ring

theorem observable_contrast_iff (h b p q : ℝ) (ht : h + b ≠ 0) (hh : h ≠ 0) :
    marginal h b p q - q = 0 ↔ p - q = 0 := by
  rw [marginal_contrast h b p q ht]
  constructor
  · intro hz
    have hmul : h * (p - q) = 0 := by
      have hz' := (div_eq_iff ht).mp hz
      simpa using hz'
    exact (mul_eq_zero.mp hmul).resolve_left hh
  · intro hz
    simp [hz]

theorem cross_contrast (h b p r q s : ℝ) (ht : h + b ≠ 0) :
    cross h b p r q s - s * marginal h b p q =
      p * (marginal h b r s - s) := by
  unfold cross marginal
  field_simp [ht] <;> ring

theorem recover_event (h b p r q s : ℝ) (ht : h + b ≠ 0)
    (hh : h ≠ 0) (hr : r - s ≠ 0) :
    recover (marginal h b p q) (marginal h b r s)
      (cross h b p r q s) s = p := by
  have hd : marginal h b r s - s ≠ 0 := by
    rw [marginal_contrast h b r s ht]
    exact div_ne_zero (mul_ne_zero hh hr) ht
  unfold recover
  apply (div_eq_iff hd).2
  exact cross_contrast h b p r q s ht

theorem centered_cross (h b p q : ℝ) (ht : h + b ≠ 0) :
    cross h b p p q q - 2 * q * marginal h b p q + q^2 =
      h * (p - q)^2 / (h + b) := by
  unfold cross marginal
  field_simp [ht] <;> ring

theorem recover_selected_weight (h b p q : ℝ) (ht : h + b ≠ 0)
    (hh : h ≠ 0) (hpq : p - q ≠ 0) :
    recoverWeight (marginal h b p q) (cross h b p p q q) q = h / (h + b) := by
  unfold recoverWeight
  rw [marginal_contrast h b p q ht, centered_cross h b p q ht]
  field_simp [ht, hh, hpq] <;> ring

theorem informative_symbol {α : Type*} (P Q : α → ℝ) (hPQ : P ≠ Q) :
    ∃ x, P x - Q x ≠ 0 := by
  classical
  by_contra hn
  apply hPQ
  funext x
  by_contra hx
  exact hn ⟨x, sub_ne_zero.mpr hx⟩

theorem singleton_recovery {α : Type*} (h b : ℝ) (P Q : α → ℝ)
    (a : α) (ht : h + b ≠ 0) (hh : h ≠ 0) (ha : P a - Q a ≠ 0) :
    ∀ x, recover (marginal h b (P x) (Q x))
      (marginal h b (P a) (Q a)) (joint h b P Q x a) (Q a) = P x := by
  intro x
  exact recover_event h b (P x) (P a) (Q x) (Q a) ht hh ha

theorem joint_identifies_law_and_weight {α : Type*} [Fintype α]
    (h b h' b' : ℝ) (P P' Q : α → ℝ)
    (ht : h + b ≠ 0) (ht' : h' + b' ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0)
    (hP : (∑ x, P x) = 1) (hP' : (∑ x, P' x) = 1) (hQ : (∑ x, Q x) = 1)
    (hPQ : P ≠ Q) (hj : ∀ x y, joint h b P Q x y = joint h' b' P' Q x y) :
    P = P' ∧ h / (h + b) = h' / (h' + b') := by
  have hm (x : α) : marginal h b (P x) (Q x) = marginal h' b' (P' x) (Q x) := by
    rw [← joint_row_formula h b P Q x hP hQ,
      ← joint_row_formula h' b' P' Q x hP' hQ]
    exact Finset.sum_congr rfl (fun y hy => hj x y)
  obtain ⟨a, ha⟩ := informative_symbol P Q hPQ
  have hda : marginal h b (P a) (Q a) - Q a ≠ 0 := by
    intro hz
    exact ha ((observable_contrast_iff h b (P a) (Q a) ht hh).mp hz)
  have ha' : P' a - Q a ≠ 0 := by
    intro hz
    apply hda
    rw [hm a]
    exact (observable_contrast_iff h' b' (P' a) (Q a) ht' hh').mpr hz
  constructor
  · funext x
    have h1 := singleton_recovery h b P Q a ht hh ha x
    have h2 := singleton_recovery h' b' P' Q a ht' hh' ha' x
    rw [← hm x, ← hm a, ← hj x a] at h2
    exact h1.symm.trans h2
  · have h1 := recover_selected_weight h b (P a) (Q a) ht hh ha
    have h2 := recover_selected_weight h' b' (P' a) (Q a) ht' hh' ha'
    change recoverWeight (marginal h b (P a) (Q a)) (joint h b P Q a a) (Q a) =
      h / (h + b) at h1
    change recoverWeight (marginal h' b' (P' a) (Q a)) (joint h' b' P' Q a a) (Q a) =
      h' / (h' + b') at h2
    rw [← hm a, ← hj a a] at h2
    exact h1.symm.trans h2

/-! Theorem 3: product background is observable under common letter margins. -/

theorem sum_marginal {α : Type*} [Fintype α] (h b : ℝ) (P Q : α → ℝ) :
    (∑ x, marginal h b (P x) (Q x)) = marginal h b (∑ x, P x) (∑ x, Q x) := by
  unfold marginal
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem marginal_common (h b p : ℝ) (ht : h + b ≠ 0) :
    marginal h b p p = p := by
  unfold marginal
  field_simp [ht] <;> ring

theorem product_background_row {α β : Type*} [Fintype β]
    (μ : α → ℝ) (ν : β → ℝ) (hν : (∑ b, ν b) = 1) (a : α) :
    tableRow (productBackground μ ν) a = μ a := by
  simp only [tableRow, productBackground]
  rw [← Finset.mul_sum, hν, mul_one]

theorem product_background_col {α β : Type*} [Fintype α]
    (μ : α → ℝ) (ν : β → ℝ) (hμ : (∑ a, μ a) = 1) (b : β) :
    tableCol (productBackground μ ν) b = ν b := by
  simp only [tableCol, productBackground]
  rw [← Finset.sum_mul, hμ, one_mul]

theorem observed_common_row {α β : Type*} [Fintype β]
    (h b : ℝ) (P Q : α × β → ℝ) (μ : α → ℝ) (ht : h + b ≠ 0)
    (hP : ∀ a, tableRow P a = μ a) (hQ : ∀ a, tableRow Q a = μ a) (a : α) :
    tableRow (observedTable h b P Q) a = μ a := by
  unfold tableRow observedTable
  rw [sum_marginal]
  change marginal h b (tableRow P a) (tableRow Q a) = μ a
  rw [hP a, hQ a]
  exact marginal_common h b (μ a) ht

theorem observed_common_col {α β : Type*} [Fintype α]
    (h b : ℝ) (P Q : α × β → ℝ) (ν : β → ℝ) (ht : h + b ≠ 0)
    (hP : ∀ a, tableCol P a = ν a) (hQ : ∀ a, tableCol Q a = ν a) (a : β) :
    tableCol (observedTable h b P Q) a = ν a := by
  unfold tableCol observedTable
  rw [sum_marginal]
  change marginal h b (tableCol P a) (tableCol Q a) = ν a
  rw [hP a, hQ a]
  exact marginal_common h b (ν a) ht

theorem infer_product_background {α β : Type*} [Fintype α] [Fintype β]
    (h b : ℝ) (P : α × β → ℝ) (μ : α → ℝ) (ν : β → ℝ)
    (ht : h + b ≠ 0) (hμ : (∑ a, μ a) = 1) (hν : (∑ a, ν a) = 1)
    (hrow : ∀ a, tableRow P a = μ a) (hcol : ∀ b, tableCol P b = ν b)
    (x : α × β) :
    inferredProduct (observedTable h b P (productBackground μ ν)) x = productBackground μ ν x := by
  unfold inferredProduct
  rw [observed_common_row h b P (productBackground μ ν) μ ht hrow
        (product_background_row μ ν hν),
      observed_common_col h b P (productBackground μ ν) ν ht hcol
        (product_background_col μ ν hμ)]
  rfl

theorem recover_inferred_product_background {α β : Type*} [Fintype α] [Fintype β]
    (h b : ℝ) (P : α × β → ℝ) (μ : α → ℝ) (ν : β → ℝ)
    (ht : h + b ≠ 0) (hh : h ≠ 0) (hμ : (∑ a, μ a) = 1) (hν : (∑ a, ν a) = 1)
    (hrow : ∀ a, tableRow P a = μ a) (hcol : ∀ b, tableCol P b = ν b)
    (a x : α × β) (ha : P a - productBackground μ ν a ≠ 0) :
    recover (observedTable h b P (productBackground μ ν) x)
      (observedTable h b P (productBackground μ ν) a)
      (joint h b P (productBackground μ ν) x a)
      (inferredProduct (observedTable h b P (productBackground μ ν)) a) = P x := by
  rw [infer_product_background h b P μ ν ht hμ hν hrow hcol a]
  exact singleton_recovery h b P (productBackground μ ν) a ht hh ha x

/-! Theorem 4: exact perturbation identities and numerical certificates. -/

theorem perturbation_identity (mx ma c qa p hx ha hc : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0) :
    recover hx ha hc qa - p =
      ((hc - c) - qa * (hx - mx) - p * (ha - ma)) / (ha - qa) := by
  unfold recover
  field_simp [hd]
  nlinarith [hm]

theorem perturbation_bound (mx ma c qa p hx ha hc ex ea ec : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0)
    (hxe : |hx - mx| ≤ ex) (hae : |ha - ma| ≤ ea) (hce : |hc - c| ≤ ec) :
    |recover hx ha hc qa - p| ≤
      (ec + |qa| * ex + |p| * ea) / |ha - qa| := by
  rw [perturbation_identity mx ma c qa p hx ha hc hm hd, abs_div]
  have hn : |(hc - c) - qa * (hx - mx) - p * (ha - ma)| ≤
      ec + |qa| * ex + |p| * ea := by
    calc
      _ = |((hc - c) + -(qa * (hx - mx))) + -(p * (ha - ma))| := by
        congr 1 <;> ring
      _ ≤ |(hc - c) + -(qa * (hx - mx))| + |-(p * (ha - ma))| := abs_add_le _ _
      _ ≤ (|hc - c| + |-(qa * (hx - mx))|) + |-(p * (ha - ma))| :=
        add_le_add_left (abs_add_le _ _) _
      _ = |hc - c| + |qa| * |hx - mx| + |p| * |ha - ma| := by
        rw [abs_neg, abs_neg, abs_mul, abs_mul]
      _ ≤ ec + |qa| * ex + |p| * ea :=
        add_le_add
          (add_le_add hce (mul_le_mul_of_nonneg_left hxe (abs_nonneg qa)))
          (mul_le_mul_of_nonneg_left hae (abs_nonneg p))
  exact (div_le_div_iff_of_pos_right (abs_pos.mpr hd)).2 hn

theorem uniform_perturbation_bound (mx ma c qa p hx ha hc ε : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - qa ≠ 0)
    (hxe : |hx - mx| ≤ ε) (hae : |ha - ma| ≤ ε) (hce : |hc - c| ≤ ε)
    (he : 0 ≤ ε) (hq0 : 0 ≤ qa) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |recover hx ha hc qa - p| ≤ (2 + qa) * ε / |ha - qa| := by
  have h := perturbation_bound mx ma c qa p hx ha hc ε ε ε hm hd hxe hae hce
  rw [abs_of_nonneg hq0, abs_of_nonneg hp0] at h
  apply h.trans
  apply (div_le_div_iff_of_pos_right (abs_pos.mpr hd)).2
  nlinarith

theorem background_perturbation_identity (mx ma c qa p hx ha hc hq : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - hq ≠ 0) :
    recover hx ha hc hq - p =
      ((hc - c) - qa * (hx - mx) - p * (ha - ma) + (hq - qa) * (p - hx)) /
        (ha - hq) := by
  unfold recover
  field_simp [hd]
  nlinarith [hm]

theorem background_perturbation_bound (mx ma c qa p hx ha hc hq ε η : ℝ)
    (hm : c - qa * mx = p * (ma - qa)) (hd : ha - hq ≠ 0)
    (hxe : |hx - mx| ≤ ε) (hae : |ha - ma| ≤ ε) (hce : |hc - c| ≤ ε)
    (hqe : |hq - qa| ≤ η) (he : 0 ≤ ε) (hη : 0 ≤ η)
    (hq0 : 0 ≤ qa) (hq1 : qa ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ hx) (hx1 : hx ≤ 1) :
    |recover hx ha hc hq - p| ≤ (3 * ε + η) / |ha - hq| := by
  rw [background_perturbation_identity mx ma c qa p hx ha hc hq hm hd, abs_div]
  have hgap : |p - hx| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbase : |(hc - c) - qa * (hx - mx) - p * (ha - ma)| ≤ 3 * ε := by
    calc
      _ = |((hc - c) + -(qa * (hx - mx))) + -(p * (ha - ma))| := by
        congr 1 <;> ring
      _ ≤ |(hc - c) + -(qa * (hx - mx))| + |-(p * (ha - ma))| := abs_add_le _ _
      _ ≤ (|hc - c| + |-(qa * (hx - mx))|) + |-(p * (ha - ma))| :=
        add_le_add_left (abs_add_le _ _) _
      _ = |hc - c| + qa * |hx - mx| + p * |ha - ma| := by
        rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hp0]
      _ ≤ ε + qa * ε + p * ε :=
        add_le_add (add_le_add hce (mul_le_mul_of_nonneg_left hxe hq0))
          (mul_le_mul_of_nonneg_left hae hp0)
      _ ≤ 3 * ε := by nlinarith
  have hextra : |(hq - qa) * (p - hx)| ≤ η := by
    rw [abs_mul]
    exact (mul_le_mul hqe hgap (abs_nonneg _) hη).trans_eq (mul_one η)
  apply (div_le_div_iff_of_pos_right (abs_pos.mpr hd)).2
  exact (abs_add_le _ _).trans (add_le_add hbase hextra)

theorem product_cell_error_bound (u v hu hv ε : ℝ)
    (hue : |hu - u| ≤ ε) (hve : |hv - v| ≤ ε) (he : 0 ≤ ε)
    (hhu0 : 0 ≤ hu) (hhu1 : hu ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |hu * hv - u * v| ≤ 2 * ε := by
  calc
    _ = |hu * (hv - v) + v * (hu - u)| := by congr 1; ring
    _ ≤ |hu * (hv - v)| + |v * (hu - u)| := abs_add_le _ _
    _ = hu * |hv - v| + v * |hu - u| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hhu0, abs_of_nonneg hv0]
    _ ≤ hu * ε + v * ε := add_le_add
      (mul_le_mul_of_nonneg_left hve hhu0) (mul_le_mul_of_nonneg_left hue hv0)
    _ ≤ 2 * ε := by nlinarith

theorem finite_event_error_bound {α : Type*} (E : Finset α) (P Q : α → ℝ)
    (ε : ℝ) (he : ∀ x ∈ E, |P x - Q x| ≤ ε) :
    |eventMass E P - eventMass E Q| ≤ E.card * ε := by
  unfold eventMass
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ E, |P x - Q x| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ x ∈ E, ε := Finset.sum_le_sum he
    _ = E.card * ε := by simp

/-! Proposition 5: the model contains literal four-letter JC comparisons. -/

theorem dna_pair_total (p : ℝ) : (∑ x : DNA × DNA, dnaPairLaw p x) = 1 := by
  norm_num [DNA, dnaPairLaw, Fintype.sum_prod_type, Fin.sum_univ_succ]
  <;> ring

theorem dna_pair_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : DNA × DNA) : 0 ≤ dnaPairLaw p x := by
  unfold dnaPairLaw
  split_ifs
  · exact div_nonneg hp0 (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr hp1) (by norm_num)

theorem dna_match_mass (p : ℝ) : eventMass matchPairs (dnaPairLaw p) = p := by
  norm_num [eventMass, matchPairs, dnaPairLaw, DNA, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  <;> ring

theorem dna_background_uniform (x : DNA × DNA) :
    dnaPairLaw (1/4) x = 1/16 := by
  unfold dnaPairLaw
  split_ifs <;> norm_num

/-! Proposition 6: sharp boundaries; these are actual distinct physical mixtures. -/

theorem one_probe_ambiguity :
    marginal 1 1 (3/4) (1/4) = marginal 1 0 (1/2) (1/4) ∧
    (3/4 : ℝ) ≠ 1/2 ∧
    cross 1 1 (3/4) (3/4) (1/4) (1/4) ≠
      cross 1 0 (1/2) (1/2) (1/4) (1/4) := by
  norm_num [marginal, cross]

theorem one_probe_joint_values :
    cross 1 1 (3/4) (3/4) (1/4) (1/4) = (5/16 : ℝ) ∧
      cross 1 0 (1/2) (1/2) (1/4) (1/4) = (1/4 : ℝ) := by
  norm_num [cross]

theorem full_dna_one_probe_ambiguity (x : DNA × DNA) :
    marginal 1 1 (dnaPairLaw (3/4) x) (dnaPairLaw (1/4) x) =
      marginal 1 0 (dnaPairLaw (1/2) x) (dnaPairLaw (1/4) x) := by
  unfold marginal dnaPairLaw
  split_ifs <;> norm_num

theorem no_signal_joint {α : Type*} (b : ℝ) (P Q : α → ℝ)
    (hb : b ≠ 0) (x y : α) : joint 0 b P Q x y = Q x * Q y := by
  unfold joint
  field_simp [hb]
  ring

theorem identical_laws_joint {α : Type*} (h b : ℝ) (Q : α → ℝ)
    (ht : h + b ≠ 0) (x y : α) : joint h b Q Q x y = Q x * Q y := by
  unfold joint
  field_simp [ht] <;> ring

theorem leaked_selector_counterexample :
    recover (1/2) (1/2) (1/2) (1/4) = (3/2 : ℝ) ∧ (1 : ℝ) < 3/2 := by
  norm_num [recover]

theorem literal_leaked_selector :
    leakedTotal = (1/2 : ℝ) ∧ leakedFirst = 1/2 ∧ leakedSecond = 1/2 ∧
      leakedBoth = 1/2 ∧ recover leakedFirst leakedSecond leakedBoth (1/4) = 3/2 := by
  norm_num [leakedTotal, leakedFirst, leakedSecond, leakedBoth, leakedMass,
    bernoulliWeight, Fintype.sum_bool, recover]

end HoldoutCalibration
