module
public import IndelMoments.Fourier

@[expose] public section

namespace IndelMoments

noncomputable section

open scoped BigOperators

theorem average_selected_product {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (S : Finset I) (f : I → Bool → ℝ) :
    average p (fun x => ∏ i ∈ S, f i (x i)) =
      ∏ i ∈ S, ∑ v : Bool, bernoulli (p i) v * f i v := by
  classical
  have heq : ∀ x : I → Bool, (∏ i ∈ S, f i (x i)) =
      ∏ i, if i ∈ S then f i (x i) else 1 := by
    intro x
    exact (Finset.prod_ite_mem_eq S (fun i => f i (x i))).symm
  rw [average_congr p heq, average_product p (fun i b => if i ∈ S then f i b else 1)]
  rw [← Finset.prod_ite_mem_eq S]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi,ite_true]
  · simpa only [hi,ite_false,mul_one] using bernoulli_mass (p i)

theorem average_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (i : I) :
    average p (fun x => if x i then 1 else 0) = p i := by
  have h := average_selected_product p {i} (fun _ v => if v then (1 : ℝ) else 0)
  simpa [Fintype.sum_bool, bernoulli] using h

theorem average_not_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (i : I) :
    average p (fun x => if x i then 0 else 1) = 1 - p i := by
  have h := average_selected_product p {i} (fun _ v => if v then (0 : ℝ) else 1)
  simpa [Fintype.sum_bool, bernoulli] using h

theorem average_indicator_pair {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (i j : I) (hij : i ≠ j) :
    average p (fun x => (if x i then 1 else 0) * (if x j then 1 else 0)) = p i * p j := by
  have h := average_selected_product p {i, j} (fun _ v => if v then (1 : ℝ) else 0)
  simpa [hij, Fintype.sum_bool, bernoulli] using h

theorem castSucc_ne_succ {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

theorem originalPairs_card {n : ℕ} (i : Fin n) : (originalPairs i).card = 2 := by
  exact Finset.card_pair (castSucc_ne_succ i)

theorem sign_beq (a b : Bool) : sign (a == b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

theorem slot_window_signal {m : ℕ} (s : Slot m) (x e z : Fin m → Bool) :
    windowSignal (slotWindow s) x e z = sign (slotBit x e z s) := by
  rcases s with ⟨i, c⟩
  cases c <;> simp [slotWindow, windowSignal, character, slotBit, sign_beq]

theorem pair_window_signal {m : ℕ} (s t : Slot m) (x e z : Fin m → Bool)
    (hst : slotPosition s < slotPosition t) :
    windowSignal (pairWindow s t) x e z =
      sign (slotBit x e z s) * sign (slotBit x e z t) := by
  rcases s with ⟨i, c⟩
  rcases t with ⟨j, f⟩
  cases c <;> cases f
  · have hij : i ≠ j := by intro h; subst j; simp [slotPosition] at hst
    simp [pairWindow, slotWindow, windowSignal, character, slotBit, hij]
  · simp [pairWindow, slotWindow, windowSignal, character, slotBit, sign_beq]
    ring
  · simp [pairWindow, slotWindow, windowSignal, character, slotBit, sign_beq]
  · have hij : i ≠ j := by intro h; subst j; simp [slotPosition] at hst
    simp [pairWindow, slotWindow, windowSignal, character, slotBit, hij, sign_beq] <;> ring

/-- Exact bridge from the slot representation to observed one-mer counts. -/
theorem one_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    oneProfile d b x e z =
      weightedCountContrast (fun s => if slotActive d b s then 1 else 0)
        (oneSlotWord x e z) := by
  rw [weighted_count_contrast_eq]
  unfold oneProfile targetSignal
  apply Finset.sum_congr rfl
  intro s _
  rw [slot_window_signal]
  simp [oneSlotWord, Fin.prod_univ_one]

/-- Exact bridge from consecutive active slots to observed overlapping two-mer
counts. Weights are 0/1; deleting inactive slots gives exactly these occurrences. -/
theorem two_profile_count_identity {m : ℕ} (d b x e z : Fin m → Bool) :
    twoProfile d b x e z =
      weightedCountContrast (fun st => adjacentWeight d b st.1 st.2)
        (twoSlotWord x e z) := by
  classical
  rw [weighted_count_contrast_eq]
  unfold twoProfile targetSignal
  apply Finset.sum_congr rfl
  intro st _
  by_cases ha : Adjacent d b st.1 st.2
  · rw [pair_window_signal st.1 st.2 x e z ha.1]
    simp [twoSlotWord, Fin.prod_univ_two]
  · simp [adjacentWeight, ha]

/-- Insertion/deletion histories are represented by all active slots in increasing
order. This is exactly consecutive-position adjacency after gaps are removed. -/
theorem adjacent_originals_iff {n : ℕ} (d b : Fin (n + 1) → Bool) (i : Fin n) :
    Adjacent d b (i.castSucc, true) (i.succ, true) ↔
      d i.castSucc = true ∧ d i.succ = true ∧ b i.succ = false := by
  constructor
  · rintro ⟨_, hl, hr, hgap⟩
    refine ⟨hl, hr, ?_⟩
    apply hgap (i.succ, false)
    · simp [slotPosition] <;> omega
    · simp [slotPosition]
  · rintro ⟨hl, hr, hb⟩
    refine ⟨?_, hl, hr, ?_⟩
    · simp [slotPosition]
    intro v hv₁ hv₂
    rcases v with ⟨j, c⟩
    cases c
    · have hj : j = i.succ := by
        apply Fin.ext
        simp [slotPosition] at hv₁ hv₂
        simp only [Fin.val_succ]
        omega
      simpa [hj, slotActive] using hb
    · simp [slotPosition] at hv₁ hv₂ <;> omega

theorem pair_homology_iff {n : ℕ} (i : Fin n) (s t : Slot (n + 1))
    (hst : slotPosition s < slotPosition t) :
    (originalPairs i = (pairWindow s t).original ∧ (pairWindow s t).inserted = ∅) ↔
      s = (i.castSucc, true) ∧ t = (i.succ, true) := by
  rcases s with ⟨j, c⟩
  rcases t with ⟨k, e⟩
  cases c <;> cases e
  · simp [pairWindow, slotWindow]
  · simp [pairWindow, slotWindow]
  · simp [pairWindow, slotWindow]
  · simp only [pairWindow, slotWindow, if_true,
      Finset.singleton_union, Finset.union_empty, Finset.empty_union,
      Prod.mk.injEq, and_true, originalPairs]
    constructor
    · intro h
      have hj : j = i.castSucc ∨ j = i.succ := by
        have hjm : j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1))) := by
          rw [h]; simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hjm
      have hk : k = i.castSucc ∨ k = i.succ := by
        have hkm : k ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1))) := by
          rw [h]; simp
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hkm
      rcases hj with hj | hj <;> rcases hk with hk | hk
      · simp [hj, hk, slotPosition] at hst
      · exact ⟨hj, hk⟩
      · simp [hj, hk, slotPosition] at hst
      · simp [hj, hk, slotPosition] at hst
    · rintro ⟨rfl, rfl⟩
      rfl

theorem conditional_one_moment {m : ℕ} (rho : ℝ) (d b : Fin m → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal (fun i : Fin m => {i}) x * oneProfile d b x e z) =
      rho * ∑ i, if d i then 1 else 0 := by
  unfold oneProfile
  rw [conditional_cross_moment]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, slotWindow,
    slotActive, Finset.mul_sum, mul_comm]
  rw [Finset.sum_ite]
  simp [mul_comm]

theorem conditional_two_moment {n : ℕ} (rho : ℝ)
    (d b : Fin (n + 1) → Bool) :
    letterAverage rho (fun x e z =>
      sourceSignal originalPairs x * twoProfile d b x e z) =
      rho ^ 2 * ∑ i : Fin n,
        (if d i.castSucc then 1 else 0) * (if d i.succ then 1 else 0) *
          (if b i.succ then 0 else 1) := by
  classical
  unfold twoProfile
  rw [conditional_cross_moment]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpoint : ∀ st : Slot (n + 1) × Slot (n + 1),
      adjacentWeight d b st.1 st.2 *
          (if originalPairs i = (pairWindow st.1 st.2).original ∧
            (pairWindow st.1 st.2).inserted = ∅ then rho ^ (originalPairs i).card else 0) =
      if st = ((i.castSucc, true), (i.succ, true)) then
        adjacentWeight d b (i.castSucc, true) (i.succ, true) * rho ^ 2 else 0 := by
    intro st
    by_cases ha : Adjacent d b st.1 st.2
    · have he := pair_homology_iff i st.1 st.2 ha.1
      by_cases hm : st = ((i.castSucc, true), (i.succ, true))
      · subst st
        simp [adjacentWeight, ha, originalPairs_card, originalPairs, pairWindow, slotWindow,castSucc_ne_succ]
      · have hne : ¬(st.1 = (i.castSucc, true) ∧ st.2 = (i.succ, true)) := by
          rintro ⟨hs, ht⟩
          exact hm (Prod.ext hs ht)
        simp [adjacentWeight, ha, he, hne, hm]
    · by_cases hm : st = ((i.castSucc, true), (i.succ, true))
      · subst st
        simp [adjacentWeight, ha]
      · simp [adjacentWeight, ha, hm]
  simp_rw [hpoint]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [adjacentWeight, adjacent_originals_iff]
  cases hd : d i.castSucc <;> cases he : d i.succ <;> cases hb : b i.succ <;>
    simp [hd, he, hb] <;> ring

/-- Main exact observable moments, valid for arbitrary real parameters algebraically
and therefore for every genuine Bernoulli probability triple. -/
theorem exact_one_moment (m : ℕ) (p rho u : ℝ) :
    fullOneMoment m p rho u = (m : ℝ) * momentOne p rho := by
  unfold fullOneMoment historyAverage
  simp_rw [conditional_one_moment, average_const, average_const_mul, average_sum,
    average_indicator]
  simp [momentOne] <;> ring

theorem exact_two_moment (n : ℕ) (p rho u : ℝ) :
    fullTwoMoment n p rho u = (n : ℝ) * momentTwo p rho u := by
  unfold fullTwoMoment historyAverage
  simp_rw [conditional_two_moment, average_const_mul, average_sum,
    average_const_mul, average_not_indicator, average_mul_const]
  simp_rw [average_indicator_pair (fun _ => p) _ _ (castSucc_ne_succ _)]
  simp [momentTwo] <;> ring

/-- Formal part of `thm:leafmoments`. -/
theorem exact_length_moment (m : ℕ) (p u : ℝ) :
    fullLengthMoment m p u = (m : ℝ) * lengthRatio p u := by
  unfold fullLengthMoment historyAverage outputLength
  simp_rw [average_add, average_const, average_sum, average_indicator]
  simp [lengthRatio] <;> ring

end

end IndelMoments
