import SpeciesSplit.Main

namespace SpeciesSplit

open scoped BigOperators
variable {ι α : Type*}

theorem monoOn_nonneg (side a b c : Bool) : 0 ≤ monoOn side a b c := by
  unfold monoOn
  split <;> norm_num

theorem monoOn_total_le_one (a b c : Bool) :
    monoOn false a b c + monoOn true a b c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> norm_num [monoOn]

theorem present_complement (side a b c : Bool) :
    presentOn side a b c = 1 - monoOn (!side) a b c := by
  cases side <;> cases a <;> cases b <;> cases c <;> norm_num [presentOn, monoOn]

theorem clone_mono_nonneg (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (side : Bool) :
    0 ≤ cloneMonoMass I u v color clone side := by
  exact Finset.sum_nonneg (fun e _ => monoOn_nonneg side _ _ _)

theorem clone_mono_total_bound (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) :
    cloneMonoMass I u v color clone false + cloneMonoMass I u v color clone true ≤
      (I.card : ℚ) := by
  calc
    _ = ∑ e ∈ I, (monoOn false (color (u e)) (clone (u e)) (color (v e)) +
        monoOn true (color (u e)) (clone (u e)) (color (v e))) := by
      simp only [cloneMonoMass, Finset.sum_add_distrib]
    _ ≤ ∑ e ∈ I, (1 : ℚ) := Finset.sum_le_sum (fun e _ => monoOn_total_le_one _ _ _)
    _ = (I.card : ℚ) := by simp

theorem represented_count_clone (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (side : Bool) :
    representedCount I (fun _ => 2) (fun e => cloneTriple (u e) (v e))
        (Sum.elim color clone) side =
      2 * ((I.card : ℚ) - cloneMonoMass I u v color clone (!side)) := by
  simp only [representedCount, cloneTriple, Sum.elim_inl, Sum.elim_inr,
    Nat.cast_ofNat, present_complement, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, cloneMonoMass]

theorem structure_count_clone (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (side : Bool) :
    structureCount I (fun _ => 2) (fun e => cloneTriple (u e) (v e))
        (Sum.elim color clone) side = cloneMonoMass I u v color clone side := by
  have hp : pairCount 2 = 1 := by rw [pair_count_value]; norm_num
  simp only [structureCount, cloneTriple, Sum.elim_inl, Sum.elim_inr, hp,
    Nat.cast_one, one_mul, cloneMonoMass]

theorem represented_clone_formula (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) :
    representedCloneScore I u v w color clone =
      2 * (1 - w) * mismatchMass I u color clone +
      w * ratioScore (I.card : ℚ) (cloneMonoMass I u v color clone false)
        (cloneMonoMass I u v color clone true) := by
  have hd : profileDup I (fun _ => 2) (fun e => cloneTriple (u e) (v e))
      (Sum.elim color clone) = 2 * mismatchMass I u color clone := by
    simp only [profileDup, duplication_triplet, cloneTriple, Sum.elim_inl,
      Sum.elim_inr, mismatchMass, Finset.mul_sum, Nat.cast_ofNat]
  unfold representedCloneScore representedScore representedStructure
  rw [hd]
  simp only [structure_count_clone, represented_count_clone, Bool.not_false, Bool.not_true,
    ratioScore, div_mul_eq_div_div]
  ring

theorem ratio_nonneg (M A B : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : A + B ≤ M) :
    0 ≤ ratioScore M A B := by
  unfold ratioScore
  exact add_nonneg (div_nonneg ha (by linarith)) (div_nonneg hb (by linarith))

theorem ratio_lower (M A B : ℚ) (hm : 0 < M)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : A + B ≤ M) :
    (A + B) / M ≤ ratioScore M A B := by
  have term (a b : ℚ) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (hs : a + b ≤ M) :
      a / M ≤ a / (M - b) := by
    by_cases hz : a = 0
    · simp [hz]
    · have hd : 0 < M - b := by have hp : 0 < a := lt_of_le_of_ne h0 (Ne.symm hz); linarith
      apply (div_le_div_iff₀ hm hd).2
      nlinarith
  have hsum := add_le_add (term A B ha hb ht) (term B A hb ha (by linarith))
  simpa only [add_div, ratioScore] using hsum

theorem ratio_upper (M A B t : ℚ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : A + B ≤ t) (hmt : t < M) :
    ratioScore M A B ≤ t / (M - t) := by
  have hd : 0 < M - t := by linarith
  have hda : 0 < M - A := by linarith
  have hdb : 0 < M - B := by linarith
  have h1 : A / (M - B) ≤ A / (M - t) := by
    apply (div_le_div_iff₀ hdb hd).2
    nlinarith
  have h2 : B / (M - A) ≤ B / (M - t) := by
    apply (div_le_div_iff₀ hda hd).2
    nlinarith
  calc
    ratioScore M A B ≤ A / (M - t) + B / (M - t) := add_le_add h1 h2
    _ = (A + B) / (M - t) := by ring
    _ ≤ t / (M - t) := (div_le_div_iff_of_pos_right hd).2 ht

theorem represented_threshold_gap (M t : ℚ) (ht : 0 ≤ t)
    (hmt : 2 * t < M) (hgap : t * (t + 1) < M) :
    representedThreshold M t < (t + 1) / (2 * M) ∧
      representedThreshold M t < 1 := by
  have hm : 0 < M := by linarith
  have hd : 0 < 2 * (M - t) := by linarith
  constructor
  · unfold representedThreshold
    apply (div_lt_div_iff₀ hd (by positivity)).2
    nlinarith
  · unfold representedThreshold
    apply (div_lt_iff₀ hd).2
    linarith

theorem represented_small_forces_agreement (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool)
    (hs : representedCloneScore I u v (1 / 2) color clone < 1) :
    EdgeAgrees I u color clone := by
  have hr := ratio_nonneg (I.card : ℚ)
    (cloneMonoMass I u v color clone false) (cloneMonoMass I u v color clone true)
    (clone_mono_nonneg I u v color clone false) (clone_mono_nonneg I u v color clone true)
    (clone_mono_total_bound I u v color clone)
  have hh : mismatchMass I u color clone < 1 := by
    rw [represented_clone_formula] at hs
    nlinarith
  intro e he
  by_contra hn
  have hterm := Finset.single_le_sum (s := I)
    (f := fun j => cut (color (u j)) (clone (u j)))
    (fun j _ => cut_nonneg _ _) he
  have hc : cut (color (u e)) (clone (u e)) = 1 := by simp [cut, hn]
  change cut (color (u e)) (clone (u e)) ≤ mismatchMass I u color clone at hterm
  rw [hc] at hterm
  linarith

theorem represented_agrees_formula (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (h : EdgeAgrees I u color clone) :
    representedCloneScore I u v w color clone =
      w * ratioScore (I.card : ℚ) (edgeMonoMass I u v color false)
        (edgeMonoMass I u v color true) := by
  have hz : mismatchMass I u color clone = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp [cut, h e he]
  have heq (side : Bool) : cloneMonoMass I u v color clone side =
      edgeMonoMass I u v color side := by
    apply Finset.sum_congr rfl
    intro e he
    rw [← h e he]
  rw [represented_clone_formula, hz, heq false, heq true]
  ring

theorem edge_mono_partition (I : Finset ι) (u v : ι → α) (color : α → Bool) :
    edgeMonoMass I u v color false + edgeMonoMass I u v color true +
      cutMass I u v color = (I.card : ℚ) := by
  calc
    _ = ∑ e ∈ I, (monoOn false (color (u e)) (color (u e)) (color (v e)) +
          monoOn true (color (u e)) (color (u e)) (color (v e)) +
          cut (color (u e)) (color (v e))) := by
      simp only [edgeMonoMass, cloneMonoMass, cutMass, Finset.sum_add_distrib]
    _ = ∑ e ∈ I, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro e _
      cases ha : color (u e) <;> cases hb : color (v e) <;> norm_num [monoOn, cut, ha, hb]
    _ = (I.card : ℚ) := by simp

theorem represented_uncut_lower (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (hm : 0 < (I.card : ℚ))
    (hs : representedCloneScore I u v (1 / 2) color clone < 1) :
    ((I.card : ℚ) - cutMass I u v color) / (2 * (I.card : ℚ)) ≤
      representedCloneScore I u v (1 / 2) color clone := by
  have hag := represented_small_forces_agreement I u v color clone hs
  have hr := ratio_lower (I.card : ℚ)
    (edgeMonoMass I u v color false) (edgeMonoMass I u v color true) hm
    (clone_mono_nonneg I u v color color false) (clone_mono_nonneg I u v color color true)
    (clone_mono_total_bound I u v color color)
  have heq : (I.card : ℚ) - cutMass I u v color =
      edgeMonoMass I u v color false + edgeMonoMass I u v color true := by
    have hp := edge_mono_partition I u v color
    linarith
  calc
    _ = ((edgeMonoMass I u v color false + edgeMonoMass I u v color true) /
          (I.card : ℚ)) / 2 := by rw [heq]; simp only [div_mul_eq_div_div]; ring
    _ ≤ ratioScore (I.card : ℚ) (edgeMonoMass I u v color false)
          (edgeMonoMass I u v color true) / 2 :=
      (div_le_div_iff_of_pos_right (by norm_num)).2 hr
    _ = representedCloneScore I u v (1 / 2) color clone := by
      rw [represented_agrees_formula I u v (1 / 2) color clone hag]
      ring

theorem cutMass_eq_cast (I : Finset ι) (u v : ι → α) (color : α → Bool) :
    cutMass I u v color = (cutCount I u v color : ℚ) := by
  simp [cutMass, cutCount, cut, Nat.cast_sum]

theorem padded_card (I : Finset ι) (L : ℕ) : (paddedEdges I L).card = I.card + L := by
  simp [paddedEdges]

theorem padded_cut_extension (I : Finset ι) (u v : ι → α)
    (L : ℕ) (color : α → Bool) :
    cutMass (paddedEdges I L) (paddedEndpoint u L false) (paddedEndpoint v L true)
      (paddedColor L color) = cutMass I u v color + (L : ℚ) := by
  simp [cutMass, paddedEdges, paddedEndpoint, paddedColor, Finset.sum_disjSum, cut]
  rfl

theorem padded_cut_bound (I : Finset ι) (u v : ι → α) (L : ℕ)
    (color : α ⊕ (Fin L × Bool) → Bool) :
    cutMass (paddedEdges I L) (paddedEndpoint u L false) (paddedEndpoint v L true) color ≤
      cutMass I u v (fun a => color (Sum.inl a)) + (L : ℚ) := by
  have hp : (∑ j : Fin L, cut (color (Sum.inr (j, false))) (color (Sum.inr (j, true)))) ≤
      (L : ℚ) := by
    calc
      _ ≤ ∑ j : Fin L, (1 : ℚ) := Finset.sum_le_sum (fun _ _ => cut_le_one _ _)
      _ = (L : ℚ) := by simp
  simpa [cutMass, paddedEdges, paddedEndpoint, Finset.sum_disjSum] using
    add_le_add_left hp (cutMass I u v (fun a => color (Sum.inl a)))

theorem polynomial_padding_size (m : ℕ) :
    (m : ℚ) + ((m * m + 1 : ℕ) : ℚ) = (m : ℚ) ^ 2 + (m : ℚ) + 1 := by
  push_cast
  ring

theorem represented_padding_reduction (I : Finset ι) (u v : ι → α) (L K : ℕ)
    (hK : 0 < K) (hKm : K ≤ I.card)
    (hlarge : (I.card : ℚ) ^ 2 + (I.card : ℚ) + 1 ≤ (I.card : ℚ) + (L : ℚ)) :
    (∃ color : α → Bool, (K : ℚ) ≤ cutMass I u v color) ↔
      ∃ color clone : α ⊕ (Fin L × Bool) → Bool,
        Proper (Sum.elim color clone : (α ⊕ (Fin L × Bool)) ⊕ (α ⊕ (Fin L × Bool)) → Bool) ∧
        representedCloneScore (paddedEdges I L) (paddedEndpoint u L false)
          (paddedEndpoint v L true) (1 / 2) color clone ≤
          representedThreshold ((I.card : ℚ) + (L : ℚ)) ((I.card : ℚ) - (K : ℚ)) := by
  let P := paddedEdges I L
  let U := paddedEndpoint u L false
  let V := paddedEndpoint v L true
  let M : ℚ := (I.card : ℚ) + (L : ℚ)
  let t : ℚ := (I.card : ℚ) - (K : ℚ)
  have hkq : 0 < (K : ℚ) := by exact_mod_cast hK
  have hkmq : (K : ℚ) ≤ (I.card : ℚ) := by exact_mod_cast hKm
  have hm : 0 < M := by
    have hc : 0 < (I.card : ℚ) := lt_of_lt_of_le hkq hkmq
    have hl : 0 ≤ (L : ℚ) := Nat.cast_nonneg L
    dsimp [M]
    linarith
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hmt : 2 * t < M := by
    dsimp [t, M]
    have hs : 0 ≤ ((I.card : ℚ) - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hgap : t * (t + 1) < M := by
    dsimp [t, M]
    have hp : 0 ≤ (K : ℚ) * (2 * (I.card : ℚ) + 1 - (K : ℚ)) :=
      mul_nonneg (le_of_lt hkq) (by linarith)
    nlinarith
  have htM : t < M := by linarith
  have hcard : (P.card : ℚ) = M := by simp [P, M, padded_card, Nat.cast_add]
  have hthreshold := represented_threshold_gap M t ht hmt hgap
  constructor
  · rintro ⟨color, hc⟩
    let extended := paddedColor L color
    have hcut : cutMass P U V extended = cutMass I u v color + (L : ℚ) :=
      padded_cut_extension I u v L color
    have hcutpos : 0 < cutMass P U V extended := by
      have hl : 0 ≤ (L : ℚ) := Nat.cast_nonneg L
      rw [hcut]
      linarith
    refine ⟨extended, extended, proper_sum_lift extended
      (proper_of_positive_cut P U V extended hcutpos), ?_⟩
    have hmono := edge_mono_partition P U V extended
    have hsum : edgeMonoMass P U V extended false + edgeMonoMass P U V extended true ≤ t := by
      rw [hcard, hcut] at hmono
      dsimp [t, M] at *
      linarith
    have hr := ratio_upper M (edgeMonoMass P U V extended false)
      (edgeMonoMass P U V extended true) t
      (clone_mono_nonneg P U V extended extended false)
      (clone_mono_nonneg P U V extended extended true) hsum htM
    have hag : EdgeAgrees P U extended extended := fun _ _ => rfl
    change representedCloneScore P U V (1 / 2) extended extended ≤ representedThreshold M t
    rw [represented_agrees_formula P U V (1 / 2) extended extended hag, hcard]
    unfold representedThreshold
    have hh := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℚ) ≤ 1 / 2)
    convert hh using 1
    simp only [div_mul_eq_div_div]
    ring
  · rintro ⟨color, clone, _, hs⟩
    change representedCloneScore P U V (1 / 2) color clone ≤ representedThreshold M t at hs
    have hsmall : representedCloneScore P U V (1 / 2) color clone < 1 :=
      lt_of_le_of_lt hs hthreshold.2
    have hl := represented_uncut_lower P U V color clone (by rw [hcard]; exact hm) hsmall
    rw [hcard] at hl
    let original : α → Bool := fun a => color (Sum.inl a)
    refine ⟨original, ?_⟩
    by_contra hnot
    have hlt : cutCount I u v original < K := by
      have hq := lt_of_not_ge hnot
      rw [cutMass_eq_cast] at hq
      exact_mod_cast hq
    have hnext := Nat.succ_le_of_lt hlt
    have hc : cutMass I u v original + 1 ≤ (K : ℚ) := by
      rw [cutMass_eq_cast]
      exact_mod_cast hnext
    have hpad : cutMass P U V color ≤ cutMass I u v original + (L : ℚ) :=
      padded_cut_bound I u v L color
    have hn : t + 1 ≤ M - cutMass P U V color := by
      dsimp [t, M]
      linarith
    have hlow : (t + 1) / (2 * M) ≤ (M - cutMass P U V color) / (2 * M) :=
      (div_le_div_iff_of_pos_right (by positivity)).2 hn
    exact (not_lt_of_ge (le_trans hlow (le_trans hl hs))) hthreshold.1

end SpeciesSplit
