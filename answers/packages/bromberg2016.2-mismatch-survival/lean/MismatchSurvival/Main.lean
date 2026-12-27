module

public import MismatchSurvival.Defs

@[expose] public section

open scoped BigOperators

namespace MismatchSurvival

theorem pair_total {α : Type*} [Fintype α] [Nonempty α] (P : PairLaw α) :
    (∑ x : α, ∑ y : α, P.mass x y) = 1 := by
  simp_rw [P.left]
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  simp [background, hc]

theorem mark_false {α : Type*} [DecidableEq α] (x y : α) :
    mark false x y = 1 - mark true x y := by
  by_cases h : x = y <;> simp [mark, h]

theorem foreign_match_row {α : Type*} [Fintype α] [DecidableEq α]
    (P : PairLaw α) (t : α) :
    (∑ x : α, ∑ y : α, P.mass x y * mark true x t) = background α := by
  simp_rw [← Finset.sum_mul, P.left]
  simp [mark, mul_ite]

theorem paired_match_row {α : Type*} [Fintype α] [DecidableEq α]
    (P : PairLaw α) :
    (∑ x : α, ∑ y : α, P.mass x y * mark true x y) = matchProbability P := by
  simp [mark, matchProbability, mul_ite]

/-- An off-diagonal word comparison has a constant conditional contribution even when
the target is inside a previously exposed overlapping suffix. -/
theorem foreign_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (target : List (α × α) → α) (b : Bool) :
    Balanced (foreign P target b) := by
  intro suffix
  cases b with
  | false =>
      change (∑ x : α, ∑ y : α, P.mass x y * mark false x (target suffix)) =
        1 - background α
      simp_rw [mark_false, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [pair_total P, foreign_match_row P (target suffix)]
  | true => exact foreign_match_row P (target suffix)

theorem paired_balanced {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : PairLaw α) (b : Bool) : Balanced (paired P b) := by
  intro suffix
  cases b with
  | false =>
      change (∑ x : α, ∑ y : α, P.mass x y * mark false x y) =
        1 - matchProbability P
      simp_rw [mark_false, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [pair_total P, paired_match_row P]
  | true => exact paired_match_row P

theorem plain_balanced {α : Type*} [Fintype α] [Nonempty α] (P : PairLaw α) :
    Balanced (plain P) := by
  intro suffix
  exact pair_total P

/-- Finite backwards elimination, with arbitrary suffix-dependent targets. -/
theorem run_product {α : Type*} [Fintype α] (Ks : List (Step α))
    (hK : ∀ K ∈ Ks, Balanced K) (suffix : List (α × α)) :
    run Ks suffix = (Ks.map Step.total).prod := by
  induction Ks generalizing suffix with
  | nil => simp [run]
  | cons K Ks ih =>
      have htail : ∀ L ∈ Ks, Balanced L := by
        intro L hL
        exact hK L (List.mem_cons_of_mem K hL)
      have hhead : Balanced K := hK K (by simp)
      simp only [run, ih htail, ← Finset.sum_mul, hhead suffix, List.map_cons, List.prod_cons]

def splitSequence {A : Type*} (n : ℕ) :
    (Fin (n + 1) → A) ≃ (A × (Fin n → A)) where
  toFun z := (z 0, fun i => z i.succ)
  invFun z := Fin.cases z.1 z.2
  left_inv z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by
    rcases z with ⟨x, tail⟩
    rfl

/-- The backwards recursion is exactly the full finite sequence assignment sum.
This is the bridge from actual correlated overlapping coordinates to the kernel proof. -/
theorem run_expansion {α : Type*} [Fintype α] (Ks : List (Step α))
    (suffix : List (α × α)) :
    run Ks suffix = ∑ z : Fin Ks.length → α × α, sequenceWeight Ks z suffix := by
  classical
  induction Ks generalizing suffix with
  | nil => simp [run, sequenceWeight]
  | cons K Ks ih =>
      calc
        run (K :: Ks) suffix =
            ∑ x : α, ∑ y : α, ∑ tail : Fin Ks.length → α × α,
              K.weight suffix x y * sequenceWeight Ks tail ((x, y) :: suffix) := by
                simp only [run, ih, Finset.mul_sum]
        _ = ∑ z : α × α, ∑ tail : Fin Ks.length → α × α,
              K.weight suffix z.1 z.2 * sequenceWeight Ks tail (z :: suffix) := by
                rw [Fintype.sum_prod_type]
        _ = ∑ z : (α × α) × (Fin Ks.length → α × α),
              K.weight suffix z.1.1 z.1.2 * sequenceWeight Ks z.2 (z.1 :: suffix) := by
                rw [Fintype.sum_prod_type (α₁ := α × α) (α₂ := Fin Ks.length → α × α)]
        _ = ∑ z : Fin (K :: Ks).length → α × α,
              sequenceWeight (K :: Ks) z suffix := by
                symm
                exact Fintype.sum_equiv (splitSequence Ks.length) _ _ (fun z => rfl)

theorem coordinate_suffix_cons {α : Type*} (z : ℕ → α × α) (i len : ℕ) :
    coordinateSuffix z i (len + 1) = z i :: coordinateSuffix z (i + 1) len := by
  simp only [coordinateSuffix, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 2
  funext j
  congr 1
  omega

/-- Exact actual-coordinate interpretation of the suffix read, with no fallback. -/
theorem offset_target_coordinate {α : Type*} (z : ℕ → α × α) (i len d : ℕ)
    (fallback : α) (hd : 0 < d) (hlen : d ≤ len) :
    offsetTarget d fallback (coordinateSuffix z (i + 1) len) = (z (i + d)).2 := by
  have hlt : d - 1 < len := by omega
  have hs : d - 1 < (coordinateSuffix z (i + 1) len).length := by
    simpa [coordinateSuffix] using hlt
  unfold offsetTarget
  rw [List.getD_eq_getElem _ _ hs]
  simp only [coordinateSuffix, List.getElem_ofFn]
  congr 2
  omega

/-- An explicit program for an off-diagonal comparison at positive offset d, with
untested sites retained.  Sites are listed in decreasing genomic coordinate order;
`some b` marks a comparison and `none` leaves its site untested.  For a valid word
window every read of offsetTarget refers to an existing higher-coordinate site. -/
theorem offset_program_law {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (sites : List (PairLaw α × Option Bool)) (d : ℕ) (fallback : α)
    (suffix : List (α × α)) :
    run (offsetProgram sites d fallback) suffix =
      (sites.map (fun z => flagWeight (background α) z.2)).prod := by
  have hb : ∀ K ∈ offsetProgram sites d fallback, Balanced K := by
    intro K hK
    rcases List.mem_map.mp hK with ⟨z, hz, rfl⟩
    rcases z with ⟨P, flag⟩
    cases flag with
    | none => exact plain_balanced P
    | some b => exact foreign_balanced P (offsetTarget d fallback) b
  rw [run_product _ hb]
  congr 1
  simp only [offsetProgram, List.map_map]
  apply List.map_congr_left
  intro z hz
  rcases z with ⟨P, flag⟩
  cases flag with
  | none => rfl
  | some b => cases b <;> rfl

theorem offset_sequence_sum {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (sites : List (PairLaw α × Option Bool)) (d : ℕ) (fallback : α)
    (suffix : List (α × α)) :
    (∑ z : Fin (offsetProgram sites d fallback).length → α × α,
      sequenceWeight (offsetProgram sites d fallback) z suffix) =
      (sites.map (fun z => flagWeight (background α) z.2)).prod := by
  rw [← run_expansion, offset_program_law]

/-- Negative offsets use the same proof after swapping the two coordinates. -/
theorem swap_match_probability {α : Type*} [Fintype α] (P : PairLaw α) :
    matchProbability (swapLaw P) = matchProbability P := by
  rfl

theorem list_range_product (N : ℕ) (f : ℕ → ℝ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem pattern_product (N : ℕ) (A : Finset ℕ) (p : ℝ)
    (hA : A ⊆ Finset.range N) :
    (1 - p) * (∏ i ∈ Finset.range N, if i ∈ A then 1 - p else p) =
      p ^ (N - A.card) * (1 - p) ^ (A.card + 1) := by
  classical
  rw [Finset.prod_ite]
  have hyes : (Finset.range N).filter (fun i => i ∈ A) = A := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
  have hno : (Finset.range N).filter (fun i => i ∉ A) = Finset.range N \ A := by
    ext i
    simp
  rw [hyes, hno]
  simp only [Finset.prod_const, Finset.card_sdiff_of_subset hA, Finset.card_range]
  rw [pow_succ]
  ring

/-- Probability of the actual event with mismatch set A in the prefix and a mismatch
at the terminal comparison.  The prefix is exposed in reverse coordinate order. -/
theorem pattern_program_law {α : Type*} [Fintype α]
    (K : ℕ → Bool → Step α) (N : ℕ) (A : Finset ℕ) (p : ℝ)
    (hA : A ⊆ Finset.range N)
    (hb : ∀ i ≤ N, ∀ b, Balanced (K i b))
    (ht : ∀ i ≤ N, ∀ b, (K i b).total = if b then p else 1 - p)
    (suffix : List (α × α)) :
    run (patternProgram K N A) suffix =
      p ^ (N - A.card) * (1 - p) ^ (A.card + 1) := by
  have hbal : ∀ L ∈ patternProgram K N A, Balanced L := by
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact hb N le_rfl false
    · rcases List.mem_map.mp hL with ⟨i, hi, rfl⟩
      have hiN : i < N := by simpa using hi
      exact hb i (by omega) _
  rw [run_product _ hbal]
  have hmap : ((patternProgram K N A).map Step.total) =
      (1 - p) :: ((List.range N).reverse.map (fun i => if i ∈ A then 1 - p else p)) := by
    simp only [patternProgram, List.map_cons, List.map_map]
    rw [ht N le_rfl false]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hiN : i < N := by simpa using hi
    simp only [Function.comp_apply]
    rw [ht i (by omega)]
    by_cases hiA : i ∈ A <;> simp [hiA]
  rw [hmap, List.prod_cons, List.map_reverse, List.prod_reverse, list_range_product]
  exact pattern_product N A p hA

theorem prefix_event_mass {α : Type*} [Fintype α]
    (K : ℕ → Bool → Step α) (r n : ℕ) (p : ℝ)
    (hb : ∀ i ≤ n + r, ∀ b, Balanced (K i b))
    (ht : ∀ i ≤ n + r, ∀ b, (K i b).total = if b then p else 1 - p)
    (suffix : List (α × α)) :
    prefixEventMass K r n suffix = prefixMass r n p := by
  unfold prefixEventMass prefixMass
  apply Finset.sum_congr rfl
  intro A hA
  exact pattern_program_law K (n + r) A p (Finset.mem_powersetCard.mp hA).1 hb ht suffix

theorem foreign_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n d : ℕ) (fallback : α) (suffix : List (α × α)) :
    prefixEventMass (fun i b => foreign (P i) (offsetTarget d fallback) b) r n suffix =
      prefixMass r n (background α) := by
  apply prefix_event_mass
  · intro i hi b
    exact foreign_balanced (P i) (offsetTarget d fallback) b
  · intro i hi b
    rfl

theorem paired_prefix_event {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (r n : ℕ) (p : ℝ)
    (hp : ∀ i ≤ n + r, matchProbability (P i) = p) (suffix : List (α × α)) :
    prefixEventMass (fun i b => paired (P i) b) r n suffix = prefixMass r n p := by
  apply prefix_event_mass
  · intro i hi b
    exact paired_balanced (P i) b
  · intro i hi b
    simp [paired, hp i hi]

theorem mismatch_card_succ (baseMatches : ℕ → Bool) (k : ℕ) :
    (mismatchSet baseMatches (k + 1)).card =
      (mismatchSet baseMatches k).card + if baseMatches k = false then 1 else 0 := by
  unfold mismatchSet
  rw [Finset.range_add_one, Finset.filter_insert]
  have hn : k ∉ (Finset.range k).filter (fun i => baseMatches i = false) := by simp
  by_cases hb : baseMatches k = false
  · simp [hb, hn]
  · simp [hb]

/-- The stopping event is derived from the observed mismatch count, not postulated. -/
theorem word_survival_exit (r k : ℕ) (baseMatches : ℕ → Bool) :
    wordSurvives r k baseMatches - wordSurvives r (k + 1) baseMatches =
      if stopsAt r k baseMatches then 1 else 0 := by
  unfold wordSurvives stopsAt
  rw [mismatch_card_succ]
  split_ifs <;> simp_all <;> omega

theorem stopping_pattern_partition (r k : ℕ) (baseMatches : ℕ → Bool) :
    (if stopsAt r k baseMatches then (1 : ℝ) else 0) =
      ∑ A ∈ (Finset.range k).powersetCard r,
        if mismatchSet baseMatches k = A ∧ baseMatches k = false then 1 else 0 := by
  classical
  have hs : mismatchSet baseMatches k ⊆ Finset.range k := Finset.filter_subset _ _
  have hm : mismatchSet baseMatches k ∈ (Finset.range k).powersetCard r ↔
      (mismatchSet baseMatches k).card = r := by simp [Finset.mem_powersetCard, hs]
  by_cases hb : baseMatches k = false
  · simp [stopsAt, hb, hm]
  · simp [stopsAt, hb]

/-- Empirical survival differences count the exact stopping length.  The universe U
must be fixed across lengths; no probabilistic independence is used. -/
theorem survival_difference {ι : Type*} (U : Finset ι) (length : ι → ℕ) (k : ℕ) :
    survival U length k - survival U length (k + 1) = histogram U length k := by
  classical
  unfold survival histogram
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : k ≤ length i
  · by_cases h1 : k + 1 ≤ length i
    · have hn : length i ≠ k := by omega
      simp [h0, h1, hn]
    · have he : length i = k := by omega
      simp [h0, h1, he]
  · have h1 : ¬ k + 1 ≤ length i := by omega
    have hn : length i ≠ k := by omega
    simp [h0, h1, hn]

/-- Linearity from the full finite data distribution to the sum of candidate exit
probabilities.  Candidate windows may overlap arbitrarily. -/
theorem expected_survival_difference {Ω ι : Type*} (outcomes : Finset Ω)
    (probability : Ω → ℝ) (U : Finset ι) (length : Ω → ι → ℕ) (k : ℕ) :
    expectedSurvival outcomes probability U length k -
        expectedSurvival outcomes probability U length (k + 1) =
      ∑ i ∈ U, ∑ z ∈ outcomes, probability z * (if length z i = k then 1 else 0) := by
  classical
  unfold expectedSurvival
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ z ∈ outcomes, (probability z * survival U (length z) k -
        probability z * survival U (length z) (k + 1))) =
      ∑ z ∈ outcomes, probability z * histogram U (length z) k := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [← mul_sub, survival_difference]
    _ = ∑ i ∈ U, ∑ z ∈ outcomes, probability z * (if length z i = k then 1 else 0) := by
      unfold histogram
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]

theorem group_candidate_rates {ι : Type*} (U : Finset ι) (p : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ U, f (p i)) =
      ∑ x ∈ U.image p, ((U.filter (fun i => p i = x)).card : ℝ) * f x := by
  classical
  symm
  calc
    (∑ x ∈ U.image p, ((U.filter (fun i => p i = x)).card : ℝ) * f x) =
      ∑ x ∈ U.image p, ∑ _i ∈ U.filter (fun i => p i = x), f x := by
        simp [nsmul_eq_mul]
    _ = ∑ i ∈ U, f (p i) :=
      Finset.sum_fiberwise_of_maps_to' (fun i hi => Finset.mem_image_of_mem p hi) f

/-- Enumerate the terminating-prefix paths rather than assuming the binomial law. -/
theorem prefix_mass_formula (r n : ℕ) (p : ℝ) :
    prefixMass r n p = normalizer r n * (1 - p) ^ (r + 1) * p ^ n := by
  unfold prefixMass
  calc
    (∑ A ∈ (Finset.range (n + r)).powersetCard r,
        p ^ (n + r - A.card) * (1 - p) ^ (A.card + 1)) =
      ∑ _A ∈ (Finset.range (n + r)).powersetCard r,
        p ^ n * (1 - p) ^ (r + 1) := by
          apply Finset.sum_congr rfl
          intro A hA
          have hc := (Finset.mem_powersetCard.mp hA).2
          simp [hc]
    _ = normalizer r n * (1 - p) ^ (r + 1) * p ^ n := by
          simp [normalizer, nsmul_eq_mul]
          ring

theorem normalizer_pos (r n : ℕ) : 0 < normalizer r n := by
  unfold normalizer
  exact_mod_cast (Nat.choose_pos (show r ≤ n + r by omega))

theorem expected_exit_factor (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    expectedExit r n q b S w = normalizer r n * normalized r q b S w n := by
  unfold expectedExit normalized moment rawWeight
  simp_rw [prefix_mass_formula]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro p hp
    ring

theorem expected_exit_normalized (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    expectedExit r n q b S w / normalizer r n = normalized r q b S w n := by
  rw [expected_exit_factor]
  exact mul_div_cancel_left₀ _ (ne_of_gt (normalizer_pos r n))

/-- The known-background annihilator removes its unknown amplitude exactly. -/
theorem transform_is_moment (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) :
    transformed r q b S w n = moment S (filteredWeight r q w) n := by
  unfold transformed normalized moment rawWeight filteredWeight
  have hpowers (p : ℝ) : p ^ (n + 1) = p ^ n * p := pow_succ p n
  simp_rw [hpowers]
  rw [mul_add, Finset.mul_sum]
  have hcancel :
      b * (1 - q) ^ (r + 1) * (q ^ n * q) -
        q * (b * (1 - q) ^ (r + 1) * q ^ n) = 0 := by ring
  calc
    b * (1 - q) ^ (r + 1) * (q ^ n * q) +
        (∑ p ∈ S, w p * (1 - p) ^ (r + 1) * (p ^ n * p)) -
        (q * (b * (1 - q) ^ (r + 1) * q ^ n) +
          ∑ p ∈ S, q * (w p * (1 - p) ^ (r + 1) * p ^ n)) =
      (∑ p ∈ S, w p * (1 - p) ^ (r + 1) * (p ^ n * p)) -
        ∑ p ∈ S, q * (w p * (1 - p) ^ (r + 1) * p ^ n) := by
          linear_combination hcancel
    _ = ∑ p ∈ S, w p * (1 - p) ^ (r + 1) * (p - q) * p ^ n := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro p hp
          ring

/-- Only two adjacent exit laws are needed at each transformed index. -/
theorem observation_transform (r n : ℕ) (q b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (bins : ℕ → ℝ)
    (h0 : bins (n + r) - bins (n + r + 1) = expectedExit r n q b S w)
    (h1 : bins (n + 1 + r) - bins (n + 1 + r + 1) =
      expectedExit r (n + 1) q b S w) :
    transformedBins r q bins n = moment S (filteredWeight r q w) n := by
  unfold transformedBins normalizedBins
  rw [h0, h1, expected_exit_normalized, expected_exit_normalized]
  exact transform_is_moment r n q b S w

/-- Elementary finite moment uniqueness.  The proof eliminates one node by replacing
m_n with m_(n+1) - a m_n; it does not assume a determinant or invertibility result. -/
theorem zero_moments (S : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ n, n < S.card → moment S w n = 0) :
    ∀ p ∈ S, w p = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a S ha ih =>
      have hred : ∀ n, n < S.card →
          moment S (fun p => w p * (p - a)) n = 0 := by
        intro n hn
        have h0 := h n (by simp only [Finset.card_insert_of_notMem ha]; omega)
        have h1 := h (n + 1) (by simp only [Finset.card_insert_of_notMem ha]; omega)
        simp only [moment, Finset.sum_insert ha] at h0 h1
        rw [pow_succ] at h1
        calc
          moment S (fun p => w p * (p - a)) n =
              (∑ p ∈ S, w p * p ^ (n + 1)) -
                a * (∑ p ∈ S, w p * p ^ n) := by
            unfold moment
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro p hp
            rw [pow_succ]
            ring
          _ = 0 := by linear_combination h1 - a * h0
      have hz := ih (fun p => w p * (p - a)) hred
      have hzS : ∀ p ∈ S, w p = 0 := by
        intro p hp
        have hpa : p - a ≠ 0 := by
          apply sub_ne_zero.mpr
          intro he
          subst p
          exact ha hp
        exact (mul_eq_zero.mp (hz p hp)).resolve_right hpa
      have hza : w a = 0 := by
        have h0 := h 0 (by simp only [Finset.card_insert_of_notMem ha]; omega)
        have hs : (∑ p ∈ S, w p) = 0 := Finset.sum_eq_zero hzS
        simpa [moment, Finset.sum_insert ha, hs] using h0
      intro p hp
      rcases Finset.mem_insert.mp hp with he | hp
      · simpa [he] using hza
      · exact hzS p hp

theorem equal_moments (S : Finset ℝ) (w v : ℝ → ℝ)
    (h : ∀ n, n < S.card → moment S w n = moment S v n) :
    ∀ p ∈ S, w p = v p := by
  have hz : ∀ n, n < S.card → moment S (fun p => w p - v p) n = 0 := by
    intro n hn
    simp only [moment, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h n hn)
  intro p hp
  exact sub_eq_zero.mp (zero_moments S (fun p => w p - v p) hz p hp)

theorem moment_masked {S U : Finset ℝ} (hSU : S ⊆ U) (w : ℝ → ℝ) (n : ℕ) :
    moment U (masked S w) n = moment S w n := by
  classical
  unfold moment
  calc
    (∑ p ∈ U, masked S w p * p ^ n) = ∑ p ∈ S, masked S w p * p ^ n := by
      symm
      apply Finset.sum_subset hSU
      intro p hpU hpS
      simp [masked, hpS]
    _ = ∑ p ∈ S, w p * p ^ n := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [masked, hp]

/-- Two mixtures, each supported on at most s distinct nodes, are determined by 2s moments.
The statement permits zero and signed weights; positivity is not needed for uniqueness. -/
theorem finite_mixture_identifiability (s : ℕ) (S T : Finset ℝ) (w v : ℝ → ℝ)
    (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → moment S w n = moment T v n) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  classical
  apply equal_moments (S ∪ T) (masked S w) (masked T v)
  intro n hn
  rw [moment_masked Finset.subset_union_left, moment_masked Finset.subset_union_right]
  apply h n
  have hc := Finset.card_union_le S T
  omega

theorem filtered_weight_pos (r : ℕ) (q p : ℝ) (w : ℝ → ℝ)
    (hw : 0 < w p) (hqp : q < p) (hp : p < 1) :
    0 < filteredWeight r q w p := by
  exact mul_pos (mul_pos hw (pow_pos (sub_pos.mpr hp) _)) (sub_pos.mpr hqp)

theorem filtered_weight_cancel (r : ℕ) (q p : ℝ) (w v : ℝ → ℝ)
    (hp1 : p ≠ 1) (hpq : p ≠ q)
    (h : filteredWeight r q w p = filteredWeight r q v p) : w p = v p := by
  have h1 : (1 - p) ^ (r + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hp1))
  have hq : p - q ≠ 0 := sub_ne_zero.mpr hpq
  unfold filteredWeight at h
  exact (mul_right_cancel₀ h1) ((mul_right_cancel₀ hq) h)

theorem filtered_endpoints (r : ℕ) (q : ℝ) (w : ℝ → ℝ) :
    filteredWeight r q w q = 0 ∧ filteredWeight r q w 1 = 0 := by
  simp [filteredWeight]

/-- Explicit source-scope theorem: unknown background amplitude does not obstruct
identification of the whole finite rate mixture, away from q and 1. -/
theorem survival_mixture_identifiability (r s : ℕ) (q b c : ℝ) (S T : Finset ℝ)
    (w v : ℝ → ℝ) (hS : S.card ≤ s) (hT : T.card ≤ s)
    (h : ∀ n, n < 2 * s → transformed r q b S w n = transformed r q c T v n)
    (hend : ∀ p ∈ S ∪ T, p ≠ 1 ∧ p ≠ q) :
    ∀ p ∈ S ∪ T, masked S w p = masked T v p := by
  classical
  have hm : ∀ n, n < 2 * s →
      moment S (filteredWeight r q w) n = moment T (filteredWeight r q v) n := by
    intro n hn
    simpa only [transform_is_moment] using h n hn
  have hz := finite_mixture_identifiability s S T (filteredWeight r q w)
    (filteredWeight r q v) hS hT hm
  intro p hp
  apply filtered_weight_cancel r q p (masked S w) (masked T v) (hend p hp).1 (hend p hp).2
  have hc := hz p hp
  by_cases hps : p ∈ S <;> by_cases hpt : p ∈ T <;>
    simpa [filteredWeight, masked, hps, hpt] using hc

theorem product_moments (S : Finset ℝ) (w : ℝ → ℝ) (a b : ℕ) :
    moment S w a * moment S w b =
      ∑ x ∈ S, ∑ y ∈ S, w x * w y * x ^ a * y ^ b := by
  unfold moment
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- Exact finite variance identity. -/
theorem dispersion_identity (S : Finset ℝ) (w : ℝ → ℝ) :
    pairEnergy S w = 2 * dispersion S w := by
  calc
    pairEnergy S w =
      ∑ x ∈ S, ∑ y ∈ S,
        (w x * w y * x ^ 2 * y ^ 0 + w x * w y * x ^ 0 * y ^ 2 -
          2 * (w x * w y * x ^ 1 * y ^ 1)) := by
            unfold pairEnergy
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            ring
    _ = moment S w 2 * moment S w 0 + moment S w 0 * moment S w 2 -
          2 * (moment S w 1 * moment S w 1) := by
            rw [product_moments S w 2 0, product_moments S w 0 2,
              product_moments S w 1 1]
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * dispersion S w := by unfold dispersion; ring

theorem pair_energy_nonneg (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) : 0 ≤ pairEnergy S w := by
  unfold pairEnergy
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro y hy
  exact mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg (x - y))

theorem dispersion_nonneg (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) : 0 ≤ dispersion S w := by
  have h0 := pair_energy_nonneg S w hw
  have hi := dispersion_identity S w
  linarith

theorem dispersion_strict (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hwx : 0 < w x) (hwy : 0 < w y) :
    0 < dispersion S w := by
  have hterm : 0 < w x * w y * (x - y) ^ 2 :=
    mul_pos (mul_pos hwx hwy) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hrow : w x * w y * (x - y) ^ 2 ≤
      ∑ z ∈ S, w x * w z * (x - z) ^ 2 := by
    apply Finset.single_le_sum _ hy
    intro z hz
    exact mul_nonneg (mul_nonneg (hw x hx) (hw z hz)) (sq_nonneg _)
  have hall : (∑ z ∈ S, w x * w z * (x - z) ^ 2) ≤ pairEnergy S w := by
    unfold pairEnergy
    apply Finset.single_le_sum _ hx
    intro z hz
    apply Finset.sum_nonneg
    intro t ht
    exact mul_nonneg (mul_nonneg (hw z hz) (hw t ht)) (sq_nonneg _)
  have hi := dispersion_identity S w
  linarith

/-- A population-level zero certificate is exact for every finite positive mixture. -/
theorem dispersion_zero_iff (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ p ∈ S, 0 < w p) : dispersion S w = 0 ↔ (S : Set ℝ).Subsingleton := by
  constructor
  · intro hz x hx y hy
    by_contra hxy
    have hpos := dispersion_strict S w (fun p hp => le_of_lt (hw p hp))
      x y hx hy hxy (hw x hx) (hw y hy)
    linarith
  · intro hs
    have he : pairEnergy S w = 0 := by
      unfold pairEnergy
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      simp [hs hx hy]
    have hi := dispersion_identity S w
    linarith

theorem shifted_moment (S : Finset ℝ) (w : ℝ → ℝ) (n k : ℕ) :
    moment S (fun p => w p * p ^ n) k = moment S w (n + k) := by
  unfold moment
  apply Finset.sum_congr rfl
  intro p hp
  rw [pow_add]
  ring

/-- Consecutive calibrated slopes increase under positive rate heterogeneity. -/
theorem moment_logconvex (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p) :
    moment S w (n + 1) ^ 2 ≤ moment S w n * moment S w (n + 2) := by
  have h0 := dispersion_nonneg S (fun p => w p * p ^ n)
    (fun p h => mul_nonneg (hw p h) (pow_nonneg (hp p h) _))
  unfold dispersion at h0
  simp only [shifted_moment, Nat.add_zero] at h0
  linarith

theorem ratio_increasing (S : Finset ℝ) (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hp : ∀ p ∈ S, 0 ≤ p)
    (h0 : 0 < moment S w n) (h1 : 0 < moment S w (n + 1)) :
    moment S w (n + 1) / moment S w n ≤
      moment S w (n + 2) / moment S w (n + 1) := by
  apply (div_le_div_iff₀ h0 h1).2
  have h := moment_logconvex S w n hw hp
  nlinarith

theorem single_rate_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hw : 0 < w p) (hqp : q < p) (hp : p < 1) :
    transformed r q b {p} w 1 / transformed r q b {p} w 0 = p := by
  classical
  rw [transform_is_moment, transform_is_moment]
  have hc : filteredWeight r q w p ≠ 0 :=
    ne_of_gt (filtered_weight_pos r q p w hw hqp hp)
  simp [moment, hc]

theorem single_amplitude_recovery (r : ℕ) (q b p : ℝ) (w : ℝ → ℝ)
    (hp1 : p ≠ 1) (hpq : p ≠ q) :
    transformed r q b {p} w 0 / ((1 - p) ^ (r + 1) * (p - q)) = w p := by
  classical
  rw [transform_is_moment]
  have h1 : (1 - p) ^ (r + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hp1))
  have hq : p - q ≠ 0 := sub_ne_zero.mpr hpq
  simp only [moment, Finset.sum_singleton, pow_zero, mul_one, filteredWeight]
  field_simp [h1, hq]
  <;> ring

/-- The transform hides p=1, but the original total mass recovers its amplitude. -/
theorem endpoint_recovery (r : ℕ) (q b perfect total : ℝ) (S : Finset ℝ) (w : ℝ → ℝ)
    (hq : q ≠ 1) (hN : total = b + perfect + moment S w 0) :
    (normalized r q b S w 0 - moment S (rawWeight r w) 0) /
        (1 - q) ^ (r + 1) = b ∧
      total - b - moment S w 0 = perfect := by
  have hd : (1 - q) ^ (r + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hq))
  constructor
  · simp only [normalized, pow_zero, mul_one, add_sub_cancel_right]
    exact mul_div_cancel_right₀ b hd
  · linarith

/-- An a posteriori deterministic interval for the one-rate estimate.  This does not
assume independent candidate windows and therefore is not a confidence statement. -/
theorem ratio_error_bound (p u0 u1 v0 e0 e1 : ℝ)
    (hp : 0 ≤ p) (hv : 0 < v0 - e0) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (h0 : |u0 - v0| ≤ e0) (h1 : |u1 - p * v0| ≤ e1) :
    |u1 / u0 - p| ≤ (e1 + p * e0) / (v0 - e0) := by
  have h0lo := (abs_le.mp h0).1
  have h0hi := (abs_le.mp h0).2
  have hu : 0 < u0 := by linarith
  have hnum : |u1 - p * u0| ≤ e1 + p * e0 := by
    calc
      |u1 - p * u0| = |(u1 - p * v0) + p * (v0 - u0)| := by congr 1; ring
      _ ≤ |u1 - p * v0| + |p * (v0 - u0)| := abs_add_le _ _
      _ = |u1 - p * v0| + p * |u0 - v0| := by
            rw [abs_mul, abs_of_nonneg hp, abs_sub_comm v0 u0]
      _ ≤ e1 + p * e0 := add_le_add h1 (mul_le_mul_of_nonneg_left h0 hp)
  have hden : v0 - e0 ≤ u0 := by linarith
  have heq : u1 / u0 - p = (u1 - p * u0) / u0 := by
    field_simp [ne_of_gt hu]
    <;> ring
  calc
    |u1 / u0 - p| = |u1 - p * u0| / u0 := by
      rw [heq, abs_div, abs_of_pos hu]
    _ ≤ (e1 + p * e0) / u0 := (div_le_div_iff_of_pos_right hu).2 hnum
    _ ≤ (e1 + p * e0) / (v0 - e0) :=
      div_le_div_of_nonneg_left (by positivity) hv hden

end MismatchSurvival
