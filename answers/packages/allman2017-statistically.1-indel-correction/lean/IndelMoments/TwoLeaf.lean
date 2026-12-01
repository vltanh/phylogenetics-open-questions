module
public import IndelMoments.Recovery

@[expose] public section

namespace IndelMoments

noncomputable section

open scoped BigOperators

/-- Integrating both independent leaf channels leaves exactly shared originals.
Inserted letters are independent between leaves even at the same ancestral site. Formal part of `lem:bridge`. -/
theorem two_leaf_window_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho₁ rho₂ : ℝ) (W₁ W₂ : Window I J) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      windowSignal W₁ x e₁ z₁ * windowSignal W₂ x e₂ z₂) =
      if W₁.original = W₂.original ∧ W₁.inserted = ∅ ∧ W₂.inserted = ∅
      then (rho₁ * rho₂) ^ W₁.original.card else 0 := by
  unfold twoLeafLetterAverage windowSignal
  have heq : ∀ x e₁ z₁ e₂ z₂,
      (character W₁.original x * character W₁.original e₁ * character W₁.inserted z₁) *
        (character W₂.original x * character W₂.original e₂ * character W₂.inserted z₂) =
      (character W₁.original x * character W₂.original x) *
        (character W₁.original e₁ *
          (character W₁.inserted z₁ *
            (character W₂.original e₂ * character W₂.inserted z₂))) := by
    intros
    ring
  simp_rw [heq, average_const_mul, average_mul_const,
    uniform_character, mutation_character, walsh_orthogonality]
  by_cases ho : W₁.original = W₂.original <;>
    by_cases hz₁ : W₁.inserted = ∅ <;> by_cases hz₂ : W₂.inserted = ∅ <;>
    simp [ho, hz₁, hz₂, mul_pow]

set_option maxHeartbeats 2000000 in
theorem two_leaf_conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho₁ rho₂ : ℝ) (a : A → Window I J) (b : B → Window I J)
    (v : A → ℝ) (w : B → ℝ) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      targetSignal a v x e₁ z₁ * targetSignal b w x e₂ z₂) =
      ∑ i, ∑ j, (v i * w j) *
        (if (a i).original = (b j).original ∧
          (a i).inserted = ∅ ∧ (b j).inserted = ∅
        then (rho₁ * rho₂) ^ (a i).original.card else 0) := by
  unfold targetSignal
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  unfold twoLeafLetterAverage
  simp_rw [average_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have heq : ∀ x e₁ z₁ e₂ z₂,
      (v i * windowSignal (a i) x e₁ z₁) *
        (w j * windowSignal (b j) x e₂ z₂) =
      (v i * w j) *
        (windowSignal (a i) x e₁ z₁ * windowSignal (b j) x e₂ z₂) := by
    intros
    ring
  simp_rw [heq, average_const_mul]
  simpa only [twoLeafLetterAverage,average_const_mul,average_mul_const] using
    congrArg (fun q => (v i * w j) * q) (two_leaf_window_moment rho₁ rho₂ (a i) (b j))

theorem two_leaf_conditional_one {m : ℕ} (rho₁ rho₂ : ℝ)
    (d₁ b₁ d₂ b₂ : Fin m → Bool) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      oneProfile d₁ b₁ x e₁ z₁ * oneProfile d₂ b₂ x e₂ z₂) =
      (rho₁ * rho₂) * ∑ i,
        (if d₁ i then 1 else 0) * (if d₂ i then 1 else 0) := by
  classical
  unfold oneProfile
  rw [two_leaf_conditional_cross_moment]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, slotWindow,
    slotActive, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj ne
    simp [ne]
  · simp

/-- Formal part of `thm:leafmoments`. -/
theorem two_leaf_exact_one (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafOneMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      (m : ℝ) * leafAmplitude p₁ rho₁ p₂ rho₂ := by
  unfold leafOneMoment twoLeafHistoryAverage historyAverage
  simp_rw [two_leaf_conditional_one, average_const, average_const_mul,
    average_sum, average_const_mul, average_mul_const, average_indicator]
  simp [leafAmplitude] <;> ring

/-- Unordered pairs whose endpoints are increasing have a unique ordering. -/
theorem ordered_pair_eq_iff {m : ℕ} (i j k l : Fin m)
    (hij : i < j) (hkl : k < l) :
    ({i, j} : Finset (Fin m)) = {k, l} ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have hi : i = k ∨ i = l := by
      have hm : i ∈ ({k, l} : Finset (Fin m)) := by rw [← h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hj : j = k ∨ j = l := by
      have hm : j ∈ ({k, l} : Finset (Fin m)) := by rw [← h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · subst i; subst j; exact (lt_irrefl _ hij).elim
    · exact ⟨hi, hj⟩
    · subst i; subst j; exact (lt_asymm hij hkl).elim
    · subst i; subst j; exact (lt_irrefl _ hij).elim
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pair_homology_gap_iff {m : ℕ} (i j : Fin m) (hij : i < j)
    (s t : Slot m) (hst : slotPosition s < slotPosition t) :
    (({i, j} : Finset (Fin m)) = (pairWindow s t).original ∧
      (pairWindow s t).inserted = ∅) ↔ s = (i, true) ∧ t = (j, true) := by
  rcases s with ⟨k, c⟩
  rcases t with ⟨l, e⟩
  cases c <;> cases e
  · simp [pairWindow, slotWindow]
  · simp [pairWindow, slotWindow]
  · simp [pairWindow, slotWindow]
  · have hkl : k < l := by simp [slotPosition] at hst; omega
    have he : (({i, j} : Finset (Fin m)) = {k, l}) ↔ k = i ∧ l = j :=
      (ordered_pair_eq_iff i j k l hij hkl).trans
        ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    simpa [pairWindow, slotWindow] using he

theorem two_leaf_pair_row {m : ℕ} (r : ℝ) (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    (∑ st : Slot m × Slot m, adjacentWeight d b st.1 st.2 *
      (if ({i, j} : Finset (Fin m)) = (pairWindow st.1 st.2).original ∧
        (pairWindow st.1 st.2).inserted = ∅ then r ^ 2 else 0)) =
      adjacentWeight d b (i, true) (j, true) * r ^ 2 := by
  classical
  have hp : ∀ st : Slot m × Slot m,
      adjacentWeight d b st.1 st.2 *
        (if ({i, j} : Finset (Fin m)) = (pairWindow st.1 st.2).original ∧
          (pairWindow st.1 st.2).inserted = ∅ then r ^ 2 else 0) =
      if st = ((i, true), (j, true)) then
        adjacentWeight d b (i, true) (j, true) * r ^ 2 else 0 := by
    intro st
    by_cases ha : Adjacent d b st.1 st.2
    · have he := pair_homology_gap_iff i j hij st.1 st.2 ha.1
      by_cases hm : st = ((i, true), (j, true))
      · subst st
        simp [pairWindow, slotWindow]
      · have hn : ¬(st.1 = (i, true) ∧ st.2 = (j, true)) := by
          rintro ⟨hs, ht⟩
          exact hm (Prod.ext hs ht)
        simp [he, hn, hm]
    · by_cases hm : st = ((i, true), (j, true))
      · subst st
        simp [adjacentWeight, ha]
      · simp [adjacentWeight, ha, hm]
  simp_rw [hp]
  simp

/-- The observable two-mer contrast keeps every pair of common surviving
originals that is consecutive in both outputs, including pairs made adjacent by
deletions. No ancestral consecutiveness is imposed. -/
theorem two_leaf_conditional_two {m : ℕ} (rho₁ rho₂ : ℝ)
    (d₁ b₁ d₂ b₂ : Fin m → Bool) :
    twoLeafLetterAverage rho₁ rho₂ (fun x e₁ z₁ e₂ z₂ =>
      twoProfile d₁ b₁ x e₁ z₁ * twoProfile d₂ b₂ x e₂ z₂) =
      (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        adjacentWeight d₁ b₁ (i, true) (j, true) *
          adjacentWeight d₂ b₂ (i, true) (j, true) := by
  classical
  unfold twoProfile
  rw [two_leaf_conditional_cross_moment]
  have hrow : ∀ st : Slot m × Slot m,
      (∑ uv : Slot m × Slot m,
        (adjacentWeight d₁ b₁ st.1 st.2 * adjacentWeight d₂ b₂ uv.1 uv.2) *
          (if (pairWindow st.1 st.2).original = (pairWindow uv.1 uv.2).original ∧
            (pairWindow st.1 st.2).inserted = ∅ ∧
            (pairWindow uv.1 uv.2).inserted = ∅
          then (rho₁ * rho₂) ^ (pairWindow st.1 st.2).original.card else 0)) =
      adjacentWeight d₁ b₁ st.1 st.2 * adjacentWeight d₂ b₂ st.1 st.2 *
        (if (pairWindow st.1 st.2).inserted = ∅ then (rho₁ * rho₂) ^ 2 else 0) := by
    rintro ⟨⟨i, c⟩, ⟨j, e⟩⟩
    cases c <;> cases e
    · simp [pairWindow, slotWindow]
    · simp [pairWindow, slotWindow]
    · simp [pairWindow, slotWindow]
    · by_cases ha : Adjacent d₁ b₁ (i, true) (j, true)
      · have hij : i < j := by have h := ha.1; simp [slotPosition] at h; omega
        have hcard : ({i, j} : Finset (Fin m)).card = 2 :=
          Finset.card_pair (ne_of_lt hij)
        have original : (pairWindow (i,true) (j,true)).original={i,j} := by
          simp [pairWindow,slotWindow]
        have inserted : (pairWindow (i,true) (j,true)).inserted=∅ := by
          simp [pairWindow,slotWindow]
        rw [original,inserted]
        simp only [and_true,true_and,hcard]
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [two_leaf_pair_row (rho₁ * rho₂) d₂ b₂ i j hij]
        simp only [ite_true]
      · simp [adjacentWeight, ha]
  simp_rw [hrow]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, pairWindow, slotWindow,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- Arbitrarily separated originals become consecutive precisely when every
intervening active slot is absent. Formal part of `lem:gap`. -/
theorem adjacent_originals_gap_iff {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    Adjacent d b (i, true) (j, true) ↔
      d i = true ∧ d j = true ∧
        (∀ k ∈ Finset.Ioo i j, d k = false) ∧
        (∀ k ∈ Finset.Ioc i j, b k = false) := by
  constructor
  · rintro ⟨_, hi, hj, hgap⟩
    refine ⟨hi, hj, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_Ioo.mp hk with ⟨hik, hkj⟩
      exact hgap (k, true) (by simp [slotPosition]; omega)
        (by simp [slotPosition]; omega)
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hik, hkj⟩
      exact hgap (k, false) (by simp [slotPosition]; omega)
        (by simp [slotPosition]; omega)
  · rintro ⟨hi, hj, hd, hb⟩
    refine ⟨by simp [slotPosition]; omega, hi, hj, ?_⟩
    rintro ⟨k, c⟩ hk₁ hk₂
    cases c
    · apply hb k
      simp only [Finset.mem_Ioc]
      simp [slotPosition] at hk₁ hk₂
      constructor <;> omega
    · apply hd k
      simp only [Finset.mem_Ioo]
      simp [slotPosition] at hk₁ hk₂
      constructor <;> omega

theorem no_bits_product {I : Type*} [DecidableEq I]
    (S : Finset I) (x : I → Bool) :
    (∏ i ∈ S, if x i then (0 : ℝ) else 1) =
      if ∀ i ∈ S, x i = false then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, ih]
      cases hx : x i <;> by_cases hs : ∀ j ∈ S, x j = false <;>
        simp [hx, hs]

theorem adjacent_weight_product {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : i < j) :
    adjacentWeight d b (i, true) (j, true) =
      ((if d i then 1 else 0) * (if d j then 1 else 0) *
        ∏ k ∈ Finset.Ioo i j, if d k then 0 else 1) *
        ∏ k ∈ Finset.Ioc i j, if b k then 0 else 1 := by
  classical
  rw [adjacentWeight, adjacent_originals_gap_iff d b i j hij,
    no_bits_product, no_bits_product]
  simp only [Finset.mem_Ioo,Finset.mem_Ioc,and_imp]
  split_ifs <;> simp_all

/-- A mixed presence/absence cylinder is evaluated directly from its finite
product law. Disjointness is the only independence-side condition. -/
theorem average_mixed_indicators {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (S T : Finset I) (hST : Disjoint S T) :
    average p (fun x =>
      (∏ i ∈ S, if x i then (1 : ℝ) else 0) *
        (∏ i ∈ T, if x i then (0 : ℝ) else 1)) =
      (∏ i ∈ S, p i) * ∏ i ∈ T, (1 - p i) := by
  classical
  have hf : ∀ x : I → Bool,
      (∏ i ∈ S, if x i then (1 : ℝ) else 0) *
        (∏ i ∈ T, if x i then (0 : ℝ) else 1) =
      ∏ i, (if i ∈ S then (if x i then (1 : ℝ) else 0) else 1) *
        (if i ∈ T then (if x i then (0 : ℝ) else 1) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
  rw [average_congr p hf, average_product p (fun i v =>
    (if i∈S then (if v then (1:ℝ) else 0) else 1)*
    (if i∈T then (if v then (0:ℝ) else 1) else 1))]
  have he : ∀ i, (∑ v : Bool, bernoulli (p i) v *
      ((if i ∈ S then (if v then (1 : ℝ) else 0) else 1) *
        (if i ∈ T then (if v then (0 : ℝ) else 1) else 1))) =
      (if i ∈ S then p i else 1) * (if i ∈ T then 1 - p i else 1) := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
    · exact (Finset.disjoint_left.mp hST hs ht).elim
    · simp [hs, ht, Fintype.sum_bool, bernoulli]
    · simp [hs, ht, Fintype.sum_bool, bernoulli]
    · simp [hs, ht, Fintype.sum_bool, bernoulli] <;> ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]

/-- Formal part of `lem:gap`. -/
theorem history_adjacent_gap {m : ℕ} (p u : ℝ)
    (i j : Fin m) (hij : i < j) :
    historyAverage p u (fun d b => adjacentWeight d b (i, true) (j, true)) =
      p ^ 2 * (1 - p) ^ (j.val - i.val - 1) * (1 - u) ^ (j.val - i.val) := by
  classical
  have hijne : i ≠ j := ne_of_lt hij
  have hdis : Disjoint ({i, j} : Finset (Fin m)) (Finset.Ioo i j) := by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ioo]
    rintro k (rfl | rfl) hk
    · exact (lt_irrefl _ hk.1).elim
    · exact (lt_irrefl _ hk.2).elim
  unfold historyAverage
  simp_rw [adjacent_weight_product _ _ i j hij,average_const_mul]
  rw [average_selected_product (fun _ : Fin m => u) (Finset.Ioc i j)
    (fun _ v => if v then (0:ℝ) else 1)]
  simp_rw [average_mul_const]
  have hd := average_mixed_indicators (fun _ : Fin m => p) {i, j}
    (Finset.Ioo i j) hdis
  have hd' : average (fun _ : Fin m => p) (fun d =>
      ((if d i then (1 : ℝ) else 0) * (if d j then 1 else 0)) *
        ∏ k ∈ Finset.Ioo i j, if d k then 0 else 1) =
      p ^ 2 * (1 - p) ^ (j.val - i.val - 1) := by
    simpa [hijne, Finset.prod_const, Fin.card_Ioo, pow_two] using hd
  rw [hd']
  simp [Fintype.sum_bool, bernoulli, Finset.prod_const, Fin.card_Ioc]

theorem adjacent_weight_eq_zero_of_not_lt {m : ℕ} (d b : Fin m → Bool)
    (i j : Fin m) (hij : ¬i < j) :
    adjacentWeight d b (i, true) (j, true) = 0 := by
  classical
  have hn : ¬Adjacent d b (i, true) (j, true) := by
    intro ha
    apply hij
    have h := ha.1
    simp [slotPosition] at h
    omega
  simp [adjacentWeight, hn]

/-- Both branches must delete each intervening ancestral position and suppress
the insertion before it; these four independent factors produce the shared-gap
parameter. -/
theorem two_leaf_history_pair {m : ℕ} (p₁ u₁ p₂ u₂ : ℝ) (i j : Fin m) :
    twoLeafHistoryAverage p₁ u₁ p₂ u₂ (fun d₁ b₁ d₂ b₂ =>
      adjacentWeight d₁ b₁ (i, true) (j, true) *
        adjacentWeight d₂ b₂ (i, true) (j, true)) =
      if i < j then (p₁ * p₂) ^ 2 * leafNoInsertion u₁ u₂ *
        leafSharedGap p₁ u₁ p₂ u₂ ^ (j.val - i.val - 1) else 0 := by
  classical
  by_cases hij : i < j
  · have hfactor :
        twoLeafHistoryAverage p₁ u₁ p₂ u₂ (fun d₁ b₁ d₂ b₂ =>
          adjacentWeight d₁ b₁ (i, true) (j, true) *
            adjacentWeight d₂ b₂ (i, true) (j, true)) =
        historyAverage p₁ u₁ (fun d b => adjacentWeight d b (i, true) (j, true)) *
          historyAverage p₂ u₂ (fun d b => adjacentWeight d b (i, true) (j, true)) := by
      unfold twoLeafHistoryAverage historyAverage
      simp_rw [average_const_mul, average_mul_const]
    rw [hfactor, history_adjacent_gap p₁ u₁ i j hij,
      history_adjacent_gap p₂ u₂ i j hij, if_pos hij]
    have he : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
    have hu₁ : (1 - u₁) ^ (j.val - i.val) =
        (1 - u₁) ^ (j.val - i.val - 1) * (1 - u₁) :=
      (congrArg (fun k : ℕ => (1 - u₁) ^ k) he).trans (pow_succ _ _)
    have hu₂ : (1 - u₂) ^ (j.val - i.val) =
        (1 - u₂) ^ (j.val - i.val - 1) * (1 - u₂) :=
      (congrArg (fun k : ℕ => (1 - u₂) ^ k) he).trans (pow_succ _ _)
    rw [hu₁, hu₂]
    simp only [leafNoInsertion, leafSharedGap, mul_pow]
    ring
  · simp_rw [adjacent_weight_eq_zero_of_not_lt _ _ i j hij]
    simp [twoLeafHistoryAverage, historyAverage, average_const, hij]

/-- Exact finite two-leaf law for the actual overlapping two-mer contrasts.
The shared ancestor is integrated out and is never observed. Formal part of `thm:leafmoments`. -/
theorem two_leaf_exact_two (m : ℕ) (p₁ rho₁ u₁ p₂ rho₂ u₂ : ℝ) :
    leafTwoMoment m p₁ rho₁ u₁ p₂ rho₂ u₂ =
      leafAmplitude p₁ rho₁ p₂ rho₂ ^ 2 * leafNoInsertion u₁ u₂ *
        gapPolynomial m (leafSharedGap p₁ u₁ p₂ u₂) := by
  classical
  unfold leafTwoMoment
  simp_rw [two_leaf_conditional_two]
  have hlinear :
      twoLeafHistoryAverage p₁ u₁ p₂ u₂ (fun d₁ b₁ d₂ b₂ =>
        (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
          adjacentWeight d₁ b₁ (i, true) (j, true) *
            adjacentWeight d₂ b₂ (i, true) (j, true)) =
      (rho₁ * rho₂) ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
        twoLeafHistoryAverage p₁ u₁ p₂ u₂ (fun d₁ b₁ d₂ b₂ =>
          adjacentWeight d₁ b₁ (i, true) (j, true) *
            adjacentWeight d₂ b₂ (i, true) (j, true)) := by
    unfold twoLeafHistoryAverage historyAverage
    simp_rw [average_const_mul,average_mul_const,average_sum]
    simp_rw [average_const_mul,average_mul_const]
  rw [hlinear]
  simp_rw [two_leaf_history_pair]
  unfold gapPolynomial
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [hij, leafAmplitude] <;> ring

/-- At least one adjacent ancestral endpoint pair contributes 1. -/
theorem gap_polynomial_positive (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    0 < gapPolynomial (n + 2) d := by
  classical
  let i : Fin (n + 2) := ⟨0, by omega⟩
  let j : Fin (n + 2) := ⟨1, by omega⟩
  have hall : ∀ a b : Fin (n + 2),
      0 ≤ (if a < b then d ^ (b.val - a.val - 1) else 0) := by
    intro a b
    split_ifs <;> positivity
  have hinner : 0 < ∑ b : Fin (n + 2),
      if i < b then d ^ (b.val - i.val - 1) else 0 := by
    apply Finset.sum_pos' (fun b _ => hall i b)
    refine ⟨j, Finset.mem_univ _, ?_⟩
    norm_num [i, j]
  unfold gapPolynomial
  apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg (fun b _ => hall a b))
  exact ⟨i, Finset.mem_univ _, hinner⟩

/-- Three positive factors are determined by their three pairwise products.
Applied first to insertion-free probabilities and then to mutation correlations,
this removes the two-leaf labeling ambiguity on a three-leaf star. -/
theorem positive_triple_products_injective (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h₁₂ : a₁ * a₂ = b₁ * b₂) (h₁₃ : a₁ * a₃ = b₁ * b₃)
    (h₂₃ : a₂ * a₃ = b₂ * b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hs : (a₁ * a₁) * (a₂ * a₃) = (b₁ * b₁) * (a₂ * a₃) := by
    calc
      (a₁ * a₁) * (a₂ * a₃) = (a₁ * a₂) * (a₁ * a₃) := by ring
      _ = (b₁ * b₂) * (b₁ * b₃) := by rw [h₁₂, h₁₃]
      _ = (b₁ * b₁) * (b₂ * b₃) := by ring
      _ = (b₁ * b₁) * (a₂ * a₃) := by rw [← h₂₃]
  have hsquare : a₁ * a₁ = b₁ * b₁ :=
    mul_right_cancel₀ (ne_of_gt (mul_pos ha₂ ha₃)) hs
  have he₁ : a₁ = b₁ := by nlinarith
  refine ⟨he₁, ?_, ?_⟩
  · apply mul_left_cancel₀ (ne_of_gt ha₁)
    simpa [← he₁] using h₁₂
  · apply mul_left_cancel₀ (ne_of_gt ha₁)
    simpa [← he₁] using h₁₃

end

end IndelMoments
