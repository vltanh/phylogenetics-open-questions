module
public import CertifiedSelection.Defs
public section

/-!
Envelope bounds, nested training, profile routing and consensus stability.
-/

namespace CertifiedSelection

open scoped BigOperators

private theorem path_nonneg {E : Type*} (f : E → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∀ p, 0 ≤ pathWeight f p := by
  intro p
  induction p with
  | nil => simp [pathWeight]
  | cons e p ih => exact mul_nonneg (hf e) ih

private theorem path_mono {E : Type*} (f g : E → ℝ)
    (hf : ∀ e, 0 ≤ f e) (hfg : ∀ e, f e ≤ g e) :
    ∀ p, pathWeight f p ≤ pathWeight g p := by
  intro p
  induction p with
  | nil => simp [pathWeight]
  | cons e p ih =>
      exact mul_le_mul (hfg e) ih (path_nonneg f hf p) (le_trans (hf e) (hfg e))


/-- Paper Theorem 1, every nonnegative finite path sum is coefficient-monotone. -/
theorem path_mass_monotone :
    ∀ {E : Type*} (paths : Finset (List E)) (f g : E → ℝ),
      (∀ e, 0 ≤ f e) → (∀ e, f e ≤ g e) → pathMass paths f ≤ pathMass paths g := by
  intro E paths f g hf hfg
  exact Finset.sum_le_sum (fun p _ => path_mono f g hf hfg p)

/-- Paper Theorem 2(a), an envelope dominates every candidate below it. -/
theorem envelope_sound :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ)
      (tree : IndexTree) (h : ℕ),
      (∀ i e, 0 ≤ f i e) → h ∈ members tree →
      pathMass paths (f h) ≤ pathMass paths (coefficientEnvelope f tree) := by
  intro E paths f tree h hf hm
  apply path_mass_monotone paths (f h) (coefficientEnvelope f tree) (hf h)
  intro e
  have helper : ∀ tr : IndexTree, ∀ j : ℕ, j ∈ members tr →
      f j e ≤ coefficientEnvelope f tr e := by
    intro tr
    induction tr with
    | leaf i =>
        intro j hj
        have heq : j = i := by simpa [members] using hj
        subst j
        exact le_rfl
    | fork a b iha ihb =>
        intro j hj
        have hab : j ∈ members a ∨ j ∈ members b := by simpa [members] using hj
        rcases hab with ha | hb
        · exact le_trans (iha j ha) (le_max_left _ _)
        · exact le_trans (ihb j hb) (le_max_right _ _)
  exact helper tree h hm

/-- Paper Theorem 2(b), optimistic score/identifier bounds preserve exact tie order. -/
theorem optimistic_rank_sound :
    ∀ (s : ℕ → ℝ) (i j least : ℕ) (upper : ℝ),
      s j ≤ upper → least ≤ j → BeforeBound (s i) upper i least → RankedBefore s i j := by
  intro s i j least upper hj hid hb
  rcases hb with hlt | ⟨heq, hi⟩
  · exact Or.inl (lt_of_le_of_lt hj hlt)
  · rcases lt_or_eq_of_le hj with hstrict | hequal
    · exact Or.inl (by simpa [heq] using hstrict)
    · exact Or.inr ⟨hequal.trans heq, le_trans hi hid⟩

/-- Paper Theorem 2(b), the stored minimum identifier is a valid descendant bound. -/
theorem minimum_id_lower :
    ∀ (tree : IndexTree) (h : ℕ), h ∈ members tree → minimumId tree ≤ h := by
  intro tree
  induction tree with
  | leaf i =>
      intro h hm
      have heq : h = i := by simpa [members] using hm
      subst h
      exact le_rfl
  | fork a b iha ihb =>
      intro h hm
      have hab : h ∈ members a ∨ h ∈ members b := by simpa [members] using hm
      rcases hab with ha | hb
      · exact le_trans (min_le_left _ _) (iha h ha)
      · exact le_trans (min_le_right _ _) (ihb h hb)

/-- Paper Theorem 2(c), a certified frontier suffices for exact top-k selection. -/
theorem top_k_certificate :
    ∀ (candidates selected : Finset ℕ) (s : ℕ → ℝ) (k : ℕ)
      (upper : ℕ → ℝ) (least : ℕ → ℕ),
      selected ⊆ candidates → selected.card = k →
      (∀ j ∈ candidates, j ∉ selected → s j ≤ upper j ∧ least j ≤ j) →
      (∀ i ∈ selected, ∀ j ∈ candidates, j ∉ selected →
        BeforeBound (s i) (upper j) i (least j)) → TopK candidates selected s k := by
  intro candidates selected s k upper least hsub hcard hbound hcut
  refine ⟨hsub, hcard, ?_⟩
  intro i hi j hj hnot
  exact optimistic_rank_sound s i j (least j) (upper j)
    (hbound j hj hnot).1 (hbound j hj hnot).2 (hcut i hi j hj hnot)

/-- Paper Theorem 3, the ensemble normalization does not change consensus rankings. -/
theorem normalization_cancels :
    ∀ {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
      (count : ℕ → E → ℝ) (Z : ℝ) (A B : Finset E),
      0 < Z →
      (normalizedObjective selected mass count Z A ≤ normalizedObjective selected mass count Z B ↔
        consensusObjective selected mass count A ≤ consensusObjective selected mass count B) := by
  intro E selected mass count Z A B hZ
  simp only [normalizedObjective, consensusObjective, ← Finset.sum_div]
  exact div_le_div_iff_of_pos_right hZ

/-- Paper Lemma 4, actual two-site training rows yield the displayed counts. -/
theorem training_counts :
    motifCounts rowsA1 = ⟨20, 15, 15⟩ ∧
    motifCounts rowsA2 = ⟨20, 9, 1⟩ ∧
    motifCounts rowsB = ⟨20, 9, 11⟩ ∧
    motifCounts rowsA = ⟨40, 24, 16⟩ ∧
    motifCounts rowsRight = ⟨40, 18, 22⟩ ∧
    motifCounts rowsRoot = ⟨80, 42, 38⟩ := by
  decide

/-- Paper Lemma 5, the seven scores include their actual training-set size factors. -/
theorem training_score_formulas :
    ∀ t : ℕ,
      trainedScore (motifCounts rowsRoot) t = rootScore t ∧
      trainedScore (motifCounts rowsA) t = leftScore t ∧
      trainedScore (motifCounts rowsRight) t = rightScore t ∧
      trainedScore (motifCounts rowsA1) t = hiddenScore t ∧
      trainedScore (motifCounts rowsA2) t = otherLeftScore t ∧
      trainedScore (motifCounts rowsB) t = rightLeafScore t := by
  intro t
  rcases training_counts with ⟨ha1, ha2, hb, ha, hr, hroot⟩
  rw [ha1, ha2, hb, ha, hr, hroot]
  norm_num [trainedScore, pairProbability, rootScore, leftScore, rightScore,
    hiddenScore, otherLeftScore, rightLeafScore]


private theorem power_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℕ) :
    a ^ t ≤ b ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) t)

private theorem power_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (t : ℕ) (ht : 0 < t) : a ^ t < b ^ t := by
  cases t with
  | zero => omega
  | succ t =>
      rw [pow_succ, pow_succ]
      calc
        a ^ t * a ≤ b ^ t * a :=
          mul_le_mul_of_nonneg_right (power_mono ha (le_of_lt hab) t) ha
        _ < b ^ t * b := mul_lt_mul_of_pos_left hab
          (pow_pos (lt_of_le_of_lt ha hab) t)

private theorem scaled_power_strict {n m a b : ℝ} (t : ℕ)
    (hn : 0 ≤ n) (hnm : n < m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    n * a ^ t < m * b ^ t := by
  calc
    n * a ^ t ≤ n * b ^ t := mul_le_mul_of_nonneg_left (power_mono ha hab t) hn
    _ < m * b ^ t := mul_lt_mul_of_pos_right hnm (pow_pos hb t)


/-- Paper Lemma 6(a), every visible nonhidden score is smaller than the root. -/
theorem root_dominates_visible :
    ∀ t : ℕ, leftScore t < rootScore t ∧ rightScore t < rootScore t ∧
      rightLeafScore t < rootScore t ∧ otherLeftScore t < rootScore t := by
  intro t
  constructor
  · exact scaled_power_strict t (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  constructor
  · exact scaled_power_strict t (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  constructor
  · exact scaled_power_strict t (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact scaled_power_strict t (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Paper Lemma 6(b), the wrong branch has a strictly larger adjusted score. -/
theorem right_branch_preferred :
    ∀ t : ℕ, 0 < t → leftScore t < rightScore t := by
  intro t ht
  exact mul_lt_mul_of_pos_left (power_strict (by norm_num : 0 ≤ (425 / 1936 : ℝ))
    (by norm_num : (425 / 1936 : ℝ) < 437 / 1936) t ht) (by norm_num)

/-- Paper Lemma 6(c), the hidden profile beats the root for t≥3. -/
theorem hidden_beats_root :
    ∀ t : ℕ, 3 ≤ t → rootScore t < hiddenScore t := by
  have h : ∀ d : ℕ, rootScore (3 + d) < hiddenScore (3 + d) := by
    intro d
    induction d with
    | zero => norm_num [rootScore, hiddenScore]
    | succ d ih =>
        have hr : rootScore (3 + (d + 1)) = rootScore (3 + d) * (559 / 2352) := by
          simp only [rootScore, show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ]
          ring
        have hh : hiddenScore (3 + (d + 1)) = hiddenScore (3 + d) * (4 / 9) := by
          simp only [hiddenScore, show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ]
          ring
        rw [hr, hh]
        calc
          rootScore (3 + d) * (559 / 2352) < hiddenScore (3 + d) * (559 / 2352) :=
            mul_lt_mul_of_pos_right ih (by norm_num)
          _ < hiddenScore (3 + d) * (4 / 9) :=
            mul_lt_mul_of_pos_left (by norm_num) (by dsimp [hiddenScore]; positivity)
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact h d

/-- Paper Theorem 7, both stated greedy rules return the strictly suboptimal root. -/
theorem strict_greedy_failure :
    ∀ t : ℕ, 3 ≤ t →
      earlyStopScore t = rootScore t ∧ hierarchicalScore t = rootScore t ∧
        rootScore t < hiddenScore t := by
  intro t ht
  rcases root_dominates_visible t with ⟨ha, hb, hbl, _⟩
  have hab : leftScore t < rightScore t := right_branch_preferred t (by omega)
  have hstop : max (leftScore t) (rightScore t) < rootScore t := max_lt ha hb
  have hm : max (leftScore t) (max (rightScore t) (rightLeafScore t)) ≤ rootScore t :=
    max_le (le_of_lt ha) (max_le (le_of_lt hb) (le_of_lt hbl))
  refine ⟨?_, ?_, hidden_beats_root t ht⟩
  · simp [earlyStopScore, hstop]
  · simp [hierarchicalScore, hab, max_eq_left hm]

/-- Paper Theorem 7's exact approximation ratio. -/
theorem greedy_ratio :
    ∀ t : ℕ, rootScore t / hiddenScore t = 4 * (1677 / 3136 : ℝ) ^ t := by
  intro t
  have hn : hiddenScore t ≠ 0 := by dsimp [hiddenScore]; positivity
  apply (div_eq_iff hn).2
  dsimp [rootScore, hiddenScore]
  calc
    80 * (559 / 2352 : ℝ) ^ t =
        80 * (((1677 / 3136 : ℝ) * (4 / 9)) ^ t) := by norm_num
    _ = (4 * (1677 / 3136 : ℝ) ^ t) * (20 * (4 / 9 : ℝ) ^ t) := by
        rw [mul_pow]
        ring

/-- Paper Lemma 8, replication preserves the strict first decision. -/
theorem replicated_branch_preferred :
    ∀ k t : ℕ, 0 < k → 0 < t →
      (40 * (k : ℝ)) * replicatedLeftBase k ^ t <
        (40 * (k : ℝ)) * replicatedRightBase k ^ t := by
  intro k t hk ht
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < (40 * (k : ℝ) + 4) ^ 2 := by positivity
  have hbase : replicatedLeftBase k < replicatedRightBase k := by
    dsimp [replicatedLeftBase, replicatedRightBase]
    apply (div_lt_div_iff_of_pos_right hd).2
    nlinarith [sq_pos_of_pos hkR]
  have ha : 0 ≤ replicatedLeftBase k := by dsimp [replicatedLeftBase]; positivity
  exact mul_lt_mul_of_pos_left (power_strict ha hbase t ht) (by positivity)

/-- Paper Lemma 9, a balanced pair of query probabilities has product at most 1/4. -/
theorem pair_probability_bound :
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → p * q ≤ 1 / 4 := by
  intro p q hp hq hsum
  have hs0 : 0 ≤ p + q := add_nonneg hp hq
  have hs2 : (p + q) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsum)]
  nlinarith [sq_nonneg (p - q)]

/-- Paper Lemma 10, all visible models in the replicated family obey this bound. -/
theorem visible_score_bound :
    ∀ (k t : ℕ) (n p q : ℝ), 0 ≤ n → n ≤ 80 * (k : ℝ) →
      0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      n * (p * q) ^ t ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t := by
  intro k t n p q hn hnmax hp hq hsum
  calc
    n * (p * q) ^ t ≤ n * (1 / 4 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_left
        (power_mono (mul_nonneg hp hq) (pair_probability_bound p q hp hq hsum) t) hn
    _ ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right hnmax (by positivity)



/-- Paper Theorem 11, the exact scalar comparison for the visible envelope. -/
theorem fixed_k_loss_bound :
    ∀ (k R t : ℕ) (visible : ℝ), 0 < R → 4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t →
      visible ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t →
      (R : ℝ) * visible < hiddenScore t := by
  intro k R t visible hR hlarge hv
  have hRR : 0 < (R : ℝ) := by exact_mod_cast hR
  have hquarter : 0 < (1 / 4 : ℝ) ^ t := by positivity
  have hscaled := mul_lt_mul_of_pos_right hlarge hquarter
  have hprod : (16 / 9 : ℝ) ^ t * (1 / 4 : ℝ) ^ t = (4 / 9 : ℝ) ^ t := by
    rw [← mul_pow]
    norm_num
  rw [hprod] at hscaled
  have hupper := mul_le_mul_of_nonneg_left hv (le_of_lt hRR)
  dsimp [hiddenScore]
  nlinarith


private theorem copies_pos (shape : CopyShape) : 0 < copies shape := by
  induction shape with
  | leaf => simp [copies]
  | fork a b iha ihb => simp only [copies]; omega

private theorem copied_aggregate (c : Counts) (shape : CopyShape) :
    aggregate (copiedBlock c shape) = scaleCounts (copies shape) c := by
  induction shape with
  | leaf => simp [copiedBlock, aggregate, scaleCounts, copies]
  | fork a b iha ihb =>
      simp only [copiedBlock, aggregate, iha, ihb, scaleCounts, addCounts, copies, Nat.add_mul]

private theorem family_aggregates (shape : CopyShape) :
    aggregate (replicatedLeft shape) = ⟨40 * copies shape, 24 * copies shape, 16 * copies shape⟩ ∧
    aggregate (replicatedRight shape) = ⟨40 * copies shape, 18 * copies shape, 22 * copies shape⟩ ∧
    aggregate (replicatedFamily shape) = ⟨80 * copies shape, 42 * copies shape, 38 * copies shape⟩ := by
  simp only [replicatedLeft, replicatedRight, replicatedFamily, aggregate,
    copied_aggregate, scaleCounts, addCounts]
  constructor
  · congr 1 <;> omega
  constructor <;> congr 1 <;> omega

private theorem aggregate_mem_all (tree : TrainingTree) : aggregate tree ∈ allNodeCounts tree := by
  cases tree <;> simp [aggregate, allNodeCounts]

private theorem greedy_member_all (t : ℕ) (tree : TrainingTree) :
    ∀ c ∈ greedyVisited t tree, c ∈ allNodeCounts tree := by
  induction tree with
  | leaf d => intro c hc; simpa [greedyVisited, allNodeCounts] using hc
  | fork a b iha ihb =>
      intro c hc
      have ha := aggregate_mem_all a
      have hb := aggregate_mem_all b
      change c ∈ ([aggregate (.fork a b), aggregate a, aggregate b] ++
        (if trainedScore (aggregate a) t < trainedScore (aggregate b) t
          then greedyVisited t b else greedyVisited t a)) at hc
      split_ifs at hc <;>
        simp only [allNodeCounts, List.mem_cons, List.mem_append] <;>
        simp only [List.mem_append, List.mem_cons] at hc <;>
        aesop

private theorem copied_balanced_bounded (base : Counts) (hbase : balancedCounts base)
    (shape : CopyShape) :
    ∀ c ∈ allNodeCounts (copiedBlock base shape),
      balancedCounts c ∧ c.rows ≤ copies shape * base.rows := by
  induction shape with
  | leaf =>
      intro c hc
      have heq : c = base := by simpa [copiedBlock, allNodeCounts] using hc
      subst c
      exact ⟨hbase, by simp [copies]⟩
  | fork a b iha ihb =>
      intro c hc
      have hcases : c = aggregate (copiedBlock base (.fork a b)) ∨
          c ∈ allNodeCounts (copiedBlock base a) ∨ c ∈ allNodeCounts (copiedBlock base b) := by
        simpa only [copiedBlock, allNodeCounts, List.mem_cons, List.mem_append] using hc
      rcases hcases with heq | hleft | hright
      · subst c
        rw [copied_aggregate]
        constructor
        · dsimp [balancedCounts, scaleCounts]
          rw [← Nat.mul_add]
          exact congrArg (fun n => copies (.fork a b) * n) hbase
        · exact le_rfl
      · rcases iha c hleft with ⟨hb, hsize⟩
        refine ⟨hb, ?_⟩
        simp only [copies, Nat.add_mul]
        omega
      · rcases ihb c hright with ⟨hb, hsize⟩
        refine ⟨hb, ?_⟩
        simp only [copies, Nat.add_mul]
        omega

private theorem right_balanced_bounded (shape : CopyShape) :
    ∀ c ∈ allNodeCounts (replicatedRight shape),
      balancedCounts c ∧ c.rows ≤ 40 * copies shape := by
  intro c hc
  have hcases : c = aggregate (replicatedRight shape) ∨
      c ∈ allNodeCounts (copiedBlock ⟨20, 9, 11⟩ shape) ∨
      c ∈ allNodeCounts (copiedBlock ⟨20, 9, 11⟩ shape) := by
    simpa only [replicatedRight, allNodeCounts, List.mem_cons, List.mem_append] using hc
  rcases hcases with heq | hm | hm
  · subst c
    rw [(family_aggregates shape).2.1]
    constructor <;> dsimp [balancedCounts] <;> omega
  · rcases copied_balanced_bounded ⟨20, 9, 11⟩ (by norm_num [balancedCounts]) shape c hm with ⟨hb, hs⟩
    exact ⟨hb, by dsimp at hs; omega⟩
  · rcases copied_balanced_bounded ⟨20, 9, 11⟩ (by norm_num [balancedCounts]) shape c hm with ⟨hb, hs⟩
    exact ⟨hb, by dsimp at hs; omega⟩

private theorem family_child_scores (shape : CopyShape) (t : ℕ) :
    trainedScore (aggregate (replicatedLeft shape)) t =
      (40 * (copies shape : ℝ)) * replicatedLeftBase (copies shape) ^ t ∧
    trainedScore (aggregate (replicatedRight shape)) t =
      (40 * (copies shape : ℝ)) * replicatedRightBase (copies shape) ^ t := by
  have hc := family_aggregates shape
  rw [hc.1, hc.2.1]
  have hden : (40 * (copies shape : ℝ) + 4) ≠ 0 := by positivity
  constructor <;>
    simp only [trainedScore, pairProbability, replicatedLeftBase, replicatedRightBase,
      Nat.cast_mul, Nat.cast_ofNat] <;>
    congr 2 <;> field_simp [hden]

private theorem family_visible_counts (shape : CopyShape) (t : ℕ) (ht : 0 < t) :
    ∀ c ∈ greedyVisited t (replicatedFamily shape),
      balancedCounts c ∧ c.rows ≤ 80 * copies shape := by
  have hc := family_aggregates shape
  have hscore := family_child_scores shape t
  have hchoose : trainedScore (aggregate (replicatedLeft shape)) t <
      trainedScore (aggregate (replicatedRight shape)) t := by
    rw [hscore.1, hscore.2]
    exact replicated_branch_preferred (copies shape) t (copies_pos shape) ht
  intro c hm
  change c ∈ ([aggregate (replicatedFamily shape), aggregate (replicatedLeft shape),
    aggregate (replicatedRight shape)] ++
      (if trainedScore (aggregate (replicatedLeft shape)) t <
          trainedScore (aggregate (replicatedRight shape)) t
        then greedyVisited t (replicatedRight shape)
        else greedyVisited t (replicatedLeft shape))) at hm
  rw [ite_eq_left hchoose] at hm
  rcases List.mem_append.mp hm with hhead | htail
  · have hcases : c = aggregate (replicatedFamily shape) ∨
        c = aggregate (replicatedLeft shape) ∨ c = aggregate (replicatedRight shape) := by
      simpa using hhead
    rcases hcases with heq | heq | heq
    · subst c; rw [hc.2.2]; constructor <;> dsimp [balancedCounts] <;> omega
    · subst c; rw [hc.1]; constructor <;> dsimp [balancedCounts] <;> omega
    · subst c; rw [hc.2.1]; constructor <;> dsimp [balancedCounts] <;> omega
  · have hn := greedy_member_all t (replicatedRight shape) c htail
    rcases right_balanced_bounded shape c hn with ⟨hb, hs⟩
    exact ⟨hb, by omega⟩

private theorem balanced_trained_bound (k t : ℕ) (c : Counts)
    (hb : balancedCounts c) (hs : c.rows ≤ 80 * k) :
    trainedScore c t ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t := by
  have hd : 0 < (c.rows : ℝ) + 4 := by positivity
  have hbal : (c.oddA : ℝ) + (c.evenC : ℝ) = (c.rows : ℝ) := by
    exact_mod_cast hb
  have hsum : ((c.oddA : ℝ) + 1) / ((c.rows : ℝ) + 4) +
      ((c.evenC : ℝ) + 1) / ((c.rows : ℝ) + 4) ≤ 1 := by
    rw [← add_div]
    apply (div_le_iff₀ hd).2
    linarith
  apply visible_score_bound k t (c.rows : ℝ)
    (((c.oddA : ℝ) + 1) / ((c.rows : ℝ) + 4))
    (((c.evenC : ℝ) + 1) / ((c.rows : ℝ) + 4))
  · positivity
  · exact_mod_cast hs
  · positivity
  · positivity
  · exact hsum

private theorem copied_leaf_count (base : Counts) (shape : CopyShape) :
    (leafModels (copiedBlock base shape)).length = copies shape := by
  induction shape with
  | leaf => simp [leafModels, copiedBlock, copies]
  | fork a b iha ihb => simp [leafModels, copiedBlock, copies, iha, ihb]

private theorem copied_leaf_eq (base : Counts) (shape : CopyShape) :
    ∀ c ∈ leafModels (copiedBlock base shape), c = base := by
  induction shape with
  | leaf => intro c hc; simpa [leafModels, copiedBlock] using hc
  | fork a b iha ihb =>
      intro c hc
      have hm : c ∈ leafModels (copiedBlock base a) ∨
          c ∈ leafModels (copiedBlock base b) := by simpa [copiedBlock, leafModels] using hc
      exact hm.elim (iha c) (ihb c)


/-- Paper Lemma 12, EarlyStop can only remove comparisons from the full greedy trace. -/
theorem early_trace_subset :
    ∀ (tree : TrainingTree) (t : ℕ) (incumbent : ℝ) (c : Counts),
      c ∈ earlyVisited t incumbent tree → c ∈ greedyVisited t tree := by
  intro tree
  induction tree with
  | leaf d => intro t incumbent c hc; simpa [earlyVisited, greedyVisited] using hc
  | fork a b iha ihb =>
      intro t incumbent c hc
      simp only [earlyVisited, greedyVisited] at hc ⊢
      split_ifs at hc ⊢ <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hc ⊢ <;>
        aesop

/-- Paper Theorem 13(a), every positive copy count has a binary-tree realization. -/
theorem copies_realize :
    ∀ k : ℕ, 0 < k → ∃ shape : CopyShape, copies shape = k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
      intro hk
      by_cases hz : k = 0
      · subst k
        exact ⟨.leaf, rfl⟩
      · obtain ⟨shape, hs⟩ := ih (Nat.pos_of_ne_zero hz)
        refine ⟨.fork .leaf shape, ?_⟩
        simp [copies, hs, Nat.add_comm]

/-- Paper Theorem 13(b), concrete recursive training trees defeat every fixed k.
The hidden list has k distinct leaf occurrences in the A1 subtree. Every such
occurrence is a fitted model on its own twenty-row subset. Its count vector and
score agree with A1, although the row identities are separate. -/
theorem replicated_tree_failure :
    ∀ (shape : CopyShape) (R t : ℕ), 0 < R →
      4 * (copies shape : ℝ) * R < (16 / 9 : ℝ) ^ t →
      (leafModels (copiedBlock ⟨20, 15, 15⟩ shape)).length = copies shape ∧
      (∀ c ∈ leafModels (copiedBlock ⟨20, 15, 15⟩ shape), trainedScore c t = hiddenScore t) ∧
      (∀ c ∈ greedyVisited t (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) ∧
      (∀ c ∈ earlyVisited t 0 (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) := by
  intro shape R t hR ht
  have hk := copies_pos shape
  have htpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rw [hz,pow_zero] at ht
    have hk' : (1 : ℝ) ≤ copies shape := by exact_mod_cast hk
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  have hgreedy : ∀ c ∈ greedyVisited t (replicatedFamily shape),
      (R : ℝ) * trainedScore c t < hiddenScore t := by
    intro c hc
    rcases family_visible_counts shape t htpos c hc with ⟨hb, hs⟩
    exact fixed_k_loss_bound (copies shape) R t (trainedScore c t) hR ht
      (balanced_trained_bound (copies shape) t c hb hs)
  refine ⟨copied_leaf_count ⟨20, 15, 15⟩ shape, ?_, hgreedy, ?_⟩
  · intro c hc
    rw [copied_leaf_eq ⟨20, 15, 15⟩ shape c hc]
    norm_num [trainedScore, pairProbability, hiddenScore]
  · intro c hc
    exact hgreedy c (early_trace_subset (replicatedFamily shape) t 0 c hc)


private theorem member_length (a : IndexTree) : 0 < (members a).length := by
  induction a with
  | leaf i => simp [members]
  | fork l r hl hr => simp only [members, List.length_append]; omega

private theorem covered_cons (j : ℕ) (a : IndexTree) (q : List IndexTree) :
    Covered j (a :: q) ↔ j ∈ members a ∨ Covered j q := by
  simp [Covered]

theorem search_invariant :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      TopK (members root).toFinset S (fun i => pathMass paths (f i)) n ∧
      (∀ j, j ∈ members root ↔ j ∈ S ∨ Covered j q) ∧
      b + remainingForks q = (members root).length - 1 := by
  intro E paths f root q S n b hf h
  induction h with
  | start =>
    simp [TopK, Covered, remainingForks]
  | @permute q r S n b h hp ih =>
    refine ⟨ih.1, fun j => ?_, ?_⟩
    · rw [ih.2.1 j]
      simp only [Covered,hp.mem_iff]
    · unfold remainingForks at *
      rw [← (hp.map (fun a => (members a).length - 1)).sum_eq]
      exact ih.2.2
  | @expand a c q S n b h ih =>
    refine ⟨ih.1, fun j => ?_, ?_⟩
    · rw [ih.2.1 j]
      simp only [covered_cons, members, List.mem_append, or_assoc]
    · have ha := member_length a
      have hc := member_length c
      have he := ih.2.2
      simp only [remainingForks,List.map_cons,List.sum_cons,members,List.length_append] at he ⊢
      omega
  | @emit i q S n b h hn hbest ih =>
    obtain ⟨⟨hs,hcard,hrank⟩,hc,he⟩ := ih
    have hcov (j) : j ∈ members root ↔ j ∈ S ∨ j = i ∨ Covered j q := by
      simpa only [covered_cons,members,List.mem_singleton] using hc j
    have hi : i ∈ (members root).toFinset := List.mem_toFinset.mpr
      ((hcov i).mpr (Or.inr (Or.inl rfl)))
    refine ⟨⟨Finset.insert_subset hi hs, by rw [Finset.card_insert_of_notMem hn, hcard], ?_⟩,
      ?_, ?_⟩
    · intro u hu j hj ho
      have hjs : j ∉ S := fun hj' => ho (Finset.mem_insert_of_mem hj')
      have hji : j ≠ i := fun heq => ho (Finset.mem_insert.mpr (Or.inl heq))
      rcases Finset.mem_insert.mp hu with rfl | hu
      · obtain ⟨a,ha,hm⟩ := ((hcov j).mp (List.mem_toFinset.mp hj)).resolve_left hjs
          |>.resolve_left hji
        exact optimistic_rank_sound _ _ _ _ _ (envelope_sound paths f a j hf hm)
          (minimum_id_lower a j hm) (hbest a ha)
      · exact hrank _ hu j hj hjs
    · intro j
      rw [hcov j, Finset.mem_insert]
      tauto
    · simpa [remainingForks,members] using he

theorem search_cost :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      1 + 2*b ≤ 2 * (members root).length - 1 := by
  intro E paths f root q S n b hf h
  have he := (search_invariant paths f root q S n b hf h).2.2
  have hp := member_length root
  omega

theorem short_threshold :
    ∀ (k R t : ℕ), 2 * (Nat.log 2 (4*k*R) + 1) ≤ t →
      4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t := by
  intro k R t ht
  have h : 4*k*R < 2 ^ (Nat.log 2 (4*k*R) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ < (2 : ℝ) ^ (Nat.log 2 (4*k*R) + 1) := by exact_mod_cast h
    _ ≤ ((16 / 9 : ℝ) ^ 2) ^ (Nat.log 2 (4*k*R) + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) ht

theorem overlap_formula :
    ∀ (query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (i : ℕ),
      overlap query rows blocks i =
        ((blocks i).sup (fun j => (query ∩ rows j).card) : ℕ) := by
  intro query rows blocks i
  have e : votes query rows = fun j => (query ∩ rows j).card := by
    funext j
    simp only [votes, ← Finset.card_filter, Finset.filter_mem_eq_inter]
  rw [overlap, e]

private lemma precedes_trans (s : ℕ → ℝ) (a b c : ℕ) :
    RankedBefore s a b → RankedBefore s b c → RankedBefore s a c := by
  unfold RankedBefore
  rintro (h | ⟨h,i⟩) (g | ⟨g,j⟩)
  · exact .inl (g.trans h)
  · exact .inl (g.trans_lt h)
  · exact .inl (g.trans_eq h)
  · exact .inr ⟨g.trans h, i.trans j⟩

private lemma precedes_total (s : ℕ → ℝ) (a b : ℕ) :
    RankedBefore s a b ∨ RankedBefore s b a := by
  rcases lt_trichotomy (s a) (s b) with h | h | h
  · exact .inr (.inl h)
  · exact (le_total a b).imp (fun e => .inr ⟨h.symm,e⟩) (fun e => .inr ⟨h,e⟩)
  · exact .inl (.inl h)

private lemma precedes_antisymm {s : ℕ → ℝ} {a b : ℕ}
    (h : RankedBefore s a b) (g : RankedBefore s b a) : a = b := by
  rcases h with h | ⟨h,i⟩ <;> rcases g with g | ⟨g,j⟩
  · exact (lt_asymm h g).elim
  · exact (h.ne g.symm).elim
  · exact (g.ne h.symm).elim
  · exact le_antisymm i j

theorem shortlist_spec :
    ∀ (models : Finset ℕ) (s : ℕ → ℝ) (b : ℕ),
      TopK models (shortlist models s b) s (min b models.card) := by
  classical
  intro models s b
  let le := fun i j => decide (RankedBefore s i j)
  let L := models.toList.mergeSort le
  have sorted : L.Pairwise (RankedBefore s) := by
    have t : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simpa only [le, decide_eq_true_eq] using precedes_trans s
    have h : ∀ a b, (le a b || le b a) = true := by
      simpa only [le, Bool.or_eq_true, decide_eq_true_eq] using precedes_total s
    simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort t h models.toList
  have perm : L.Perm models.toList := List.mergeSort_perm _ _
  have mem (i : ℕ) : i ∈ L ↔ i ∈ models := perm.mem_iff.trans Finset.mem_toList
  change TopK models (L.take b).toFinset s (min b models.card)
  refine ⟨fun i hi => (mem i).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)), ?_, ?_⟩
  · have nd := (perm.nodup_iff.mpr models.nodup_toList).sublist (List.take_sublist b L)
    rw [List.toFinset_card_of_nodup nd, List.length_take, perm.length_eq, Finset.length_toList]
  · intro i hi j hj hn
    have cut := List.take_append_drop b L
    have pw : (L.take b ++ L.drop b).Pairwise (RankedBefore s) := cut.symm ▸ sorted
    have hj' : j ∈ L.take b ++ L.drop b := by rw [cut]; exact (mem j).mpr hj
    exact (List.pairwise_append.mp pw).2.2 i (List.mem_toFinset.mp hi) j
      ((List.mem_append.mp hj').resolve_left (fun h => hn (List.mem_toFinset.mpr h)))

theorem routing_work :
    ∀ (queries models : Finset ℕ) (s : ℕ → ℕ → ℝ) (b : ℕ),
      (∑ q ∈ queries, (shortlist models (s q) b).card) =
        queries.card * min b models.card := by
  intro queries models s b
  simp only [(shortlist_spec models _ b).2.1, Finset.sum_const, smul_eq_mul]

theorem ancestor_selected :
    ∀ (models query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (b i j : ℕ),
      i ∈ models → i ≤ j → blocks j ⊆ blocks i →
      j ∈ shortlist models (overlap query rows blocks) b →
      i ∈ shortlist models (overlap query rows blocks) b := by
  intro models query rows blocks b i j hi le sub hj
  let s := overlap query rows blocks
  have hs : s j ≤ s i := by
    unfold s overlap
    exact_mod_cast (Finset.sup_mono (f := votes query rows) sub)
  have before : RankedBefore s i j :=
    hs.lt_or_eq.imp_right fun h => ⟨h,le⟩
  by_contra hn
  have eq := precedes_antisymm before ((shortlist_spec models s b).2.2 j hj i hi hn)
  exact hn (eq.symm ▸ hj)

theorem retained_hits :
    ∀ (reports route full reduced : Finset ℕ) (mass : ℕ → ℝ) (k : ℕ),
      TopK reports full mass (min k reports.card) →
      TopK (reports ∩ route) reduced mass (min k (reports ∩ route).card) →
      full ∩ reduced = full ∩ route ∧ (reduced = full ↔ full ⊆ route) := by
  intro reports route full reduced mass k h g
  have sub : reduced ⊆ route := g.1.trans Finset.inter_subset_right
  have size : reduced.card ≤ full.card := by
    rw [g.2.1, h.2.1]
    exact min_le_min_left _ (Finset.card_le_card Finset.inter_subset_left)
  have incl : full ∩ route ⊆ reduced := by
    intro i hi
    obtain ⟨hf,hr⟩ := Finset.mem_inter.mp hi
    have hm := Finset.mem_inter.mpr ⟨h.1 hf,hr⟩
    by_contra hn
    have lt : reduced.card < (reports ∩ route).card :=
      Finset.card_lt_card ⟨g.1, fun back => hn (back hm)⟩
    have lk : k < (reports ∩ route).card := by rw [g.2.1] at lt; omega
    have sg : reduced.card = k := g.2.1.trans (min_eq_left lk.le)
    have extra : ¬reduced ⊆ full := by
      intro d
      have eq := Finset.eq_of_subset_of_card_le d (by rw [sg, h.2.1]; exact min_le_left _ _)
      exact hn (eq.symm ▸ hf)
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp extra
    have e := precedes_antisymm (h.2.2 i hf j (Finset.mem_inter.mp (g.1 hj)).1 hj')
      (g.2.2 j hj i hm hn)
    exact hn (e.symm ▸ hj)
  constructor
  · exact le_antisymm (Finset.inter_subset_inter (Finset.Subset.refl _) sub)
      (Finset.subset_inter Finset.inter_subset_left incl)
  · exact ⟨fun e => e ▸ sub, fun hsub => (Finset.eq_of_subset_of_card_le
      ((Finset.subset_inter (Finset.Subset.refl _) hsub).trans incl) size).symm⟩

private lemma contribution {E : Type*} (S : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
    (A : Finset E) :
    consensusObjective S mass count A = ∑ i ∈ S, mass i * ∑ e ∈ A, count i e := by
  unfold consensusObjective edgeWeight
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private lemma control {E : Type*} (S U : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
    (A : Finset E) (C : ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hc : ∀ i, 0 ≤ ∑ e ∈ A, count i e)
    (ha : ∀ i, ∑ e ∈ A, count i e ≤ C) :
    consensusObjective S mass count A ≤ consensusObjective U mass count A + omitted S U mass * C := by
  rw [contribution, contribution]
  let f := fun i => mass i * ∑ e ∈ A, count i e
  have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := S) (s₂ := U))
  rw [Finset.sdiff_inter_self_left] at h
  have l : ∑ i ∈ S ∩ U, f i ≤ ∑ i ∈ U, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun i _ _ => mul_nonneg (hm i) (hc i))
  have r : ∑ i ∈ S \ U, f i ≤ omitted S U mass * C := by
    rw [omitted, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hm i)
  change ∑ i ∈ S, f i ≤ ∑ i ∈ U, f i + _
  linarith

theorem consensus_margin :
    ∀ {E : Type*} (full reduced : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
      (A B : Finset E) (C : ℝ),
      (∀ i, 0 ≤ mass i) →
      (∀ i, 0 ≤ ∑ e ∈ A, count i e) → (∀ i, ∑ e ∈ A, count i e ≤ C) →
      (∀ i, 0 ≤ ∑ e ∈ B, count i e) → (∀ i, ∑ e ∈ B, count i e ≤ C) →
      (omitted full reduced mass + omitted reduced full mass) * C <
        consensusObjective full mass count A - consensusObjective full mass count B →
      consensusObjective reduced mass count B < consensusObjective reduced mass count A := by
  intro E full reduced mass count A B C hm a a' b b' gap
  have t := control full reduced mass count A C hm a a'
  have u := control reduced full mass count B C hm b b'
  linarith

theorem adaptive_work :
    ∀ (queries models : Finset ℕ) (query rows blocks : ℕ → Finset ℕ) (b minimum : ℕ),
      let weak := queries.filter fun q => (blocks 0).sup (votes (query q) rows) < minimum
      (∑ q ∈ queries, (adaptiveRoute models b minimum (query q) rows blocks).card) =
        weak.card * models.card + (queries.card - weak.card) * min b models.card := by
  intro queries models query rows blocks b minimum weak
  let p := fun q => (blocks 0).sup (votes (query q) rows) < minimum
  have split (q : ℕ) :
      (adaptiveRoute models b minimum (query q) rows blocks).card =
      if p q then models.card else min b models.card := by
    unfold adaptiveRoute p
    split
    · rfl
    · exact (shortlist_spec _ _ _).2.1
  have sum := Finset.card_filter_add_card_filter_not (s := queries) p
  change weak.card + _ = _ at sum
  simp only [split, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  unfold weak p at *
  rw [show (queries.filter fun q => ¬(blocks 0).sup (votes (query q) rows) < minimum).card =
        queries.card - (queries.filter fun q => (blocks 0).sup (votes (query q) rows) < minimum).card
        from by omega]

theorem replacement_mass :
    ∀ (reports full reduced : Finset ℕ) (mass : ℕ → ℝ) (k : ℕ),
      (∀ i, 0 ≤ mass i) → TopK reports full mass k →
      reduced ⊆ reports → reduced.card ≤ k →
      omitted reduced full mass ≤ omitted full reduced mass := by
  intro reports full reduced mass k hm top sub small
  have card : (reduced \ full).card ≤ (full \ reduced).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm full reduced, top.2.1]
    exact Nat.sub_le_sub_right small _
  unfold omitted
  by_cases ne : (reduced \ full).Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ mass ne
    have lo (i : ℕ) (hi : i ∈ full \ reduced) : mass j ≤ mass i := by
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
      exact (top.2.2 i (Finset.mem_sdiff.mp hi).1 j (sub h1) h2).elim le_of_lt (fun h => h.1.le)
    calc
      _ ≤ ∑ _i ∈ reduced \ full, mass j := Finset.sum_le_sum hmax
      _ ≤ ∑ _i ∈ full \ reduced, mass j := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (hm j)
      _ ≤ _ := Finset.sum_le_sum lo
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hm i

theorem consensus_regret :
    ∀ {E : Type*} (reports full reduced : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
      (A B : Finset E) (C : ℝ) (k : ℕ),
      (∀ i, 0 ≤ mass i) → TopK reports full mass k →
      reduced ⊆ reports → reduced.card ≤ k → 0 ≤ C →
      (∀ i, 0 ≤ ∑ e ∈ A, count i e) → (∀ i, ∑ e ∈ A, count i e ≤ C) →
      (∀ i, 0 ≤ ∑ e ∈ B, count i e) → (∀ i, ∑ e ∈ B, count i e ≤ C) →
      consensusObjective reduced mass count A ≤ consensusObjective reduced mass count B →
      consensusObjective full mass count A - consensusObjective full mass count B ≤
        2 * omitted full reduced mass * C := by
  intro E reports full reduced mass count A B C k hm top sub small pos a a' b b' le
  have r := replacement_mass reports full reduced mass k hm top sub small
  have t := control full reduced mass count A C hm a a'
  have u := control reduced full mass count B C hm b b'
  linarith [mul_le_mul_of_nonneg_right r pos]

theorem root_selected :
    ∀ (models query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (b minimum : ℕ),
      0 ∈ models → 0 < b → (∀ i ∈ models, blocks i ⊆ blocks 0) →
      0 ∈ adaptiveRoute models b minimum query rows blocks := by
  intro models query rows blocks b minimum root hb sub
  unfold adaptiveRoute
  split
  · exact root
  · have h := shortlist_spec models (overlap query rows blocks) b
    have hp : 0 < min b models.card :=
      lt_min hb (Finset.card_pos.mpr ⟨0,root⟩)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (h.2.1.symm ▸ hp :
      0 < (shortlist models (overlap query rows blocks) b).card)
    exact ancestor_selected models query rows blocks b 0 j root (Nat.zero_le _) (sub j (h.1 hj)) hj

theorem regret_attained :
    let mass : ℕ → ℝ := fun _ => 1
    let count : ℕ → Bool → ℝ := fun i e =>
      if (i = 0 ∨ i = 1) ∧ e = true ∨ i = 2 ∧ e = false then 1 else 0
    let full : Finset ℕ := {0,1}
    let reduced : Finset ℕ := {0,2}
    TopK {0,1,2} full mass 2 ∧ TopK {0,2} reduced mass 2 ∧
    (∀ i e, 0 ≤ count i e ∧ count i e ≤ 1) ∧
    consensusObjective reduced mass count {true} = consensusObjective reduced mass count {false} ∧
    omitted full reduced mass = 1 ∧
    consensusObjective full mass count {true} - consensusObjective full mass count {false} = 2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [TopK, RankedBefore, Finset.subset_iff]
  · norm_num [TopK, RankedBefore, Finset.subset_iff]
  · intro i e
    split <;> norm_num
  · norm_num [consensusObjective, edgeWeight, Finset.filter_insert, Finset.filter_singleton]
  · norm_num [omitted, show ({0,1} : Finset ℕ) \ {0,2} = {1} by decide]
  · norm_num [consensusObjective, edgeWeight, Finset.filter_insert, Finset.filter_singleton]

end CertifiedSelection
