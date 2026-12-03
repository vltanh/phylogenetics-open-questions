module

public import MismatchSurvival.Main

@[expose] public section

open scoped BigOperators

namespace MismatchSurvival

/-! A direct finite-world assembly.  A world stores actual paired symbols in decreasing
physical-coordinate order.  Its probability is the product of the original site laws;
its mismatch set is computed from those symbols and the actual exposed suffix. -/

-- BEGIN ASSEMBLY DEFINITIONS
universe u

abbrev RawWorld (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => (α × α) × RawWorld α n

noncomputable instance rawWorldFintype (α : Type*) [Fintype α] (n : ℕ) :
    Fintype (RawWorld α n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
      letI : Fintype (RawWorld α n) := ih
      exact inferInstanceAs (Fintype ((α × α) × RawWorld α n))

structure RawModel (α : Type*) [Fintype α] where
  law : ℕ → PairLaw α
  test : ℕ → List (α × α) → α → α → Bool

def RawRows {α : Type*} [Fintype α] (M : RawModel α) (p : ℝ) : Prop :=
  ∀ i suffix,
    (∑ x : α, ∑ y : α, (M.law i).mass x y *
      (if M.test i suffix x y then 1 else 0)) = p ∧
    (∑ x : α, ∑ y : α, (M.law i).mass x y *
      (if M.test i suffix x y then 0 else 1)) = 1 - p

def rawMass {α : Type*} [Fintype α] (M : RawModel α) :
    (n : ℕ) → RawWorld α n → ℝ
  | 0, _ => 1
  | n + 1, z => (M.law n).mass z.1.1 z.1.2 * rawMass M n z.2

def actualMismatches {α : Type*} [Fintype α] (M : RawModel α) :
    (n : ℕ) → RawWorld α n → List (α × α) → Finset ℕ
  | 0, _, _ => ∅
  | n + 1, z, suffix =>
      let previous := actualMismatches M n z.2 (z.1 :: suffix)
      if M.test n suffix z.1.1 z.1.2 then previous else insert n previous

def rawPrefixSurvives {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) : ℝ :=
  if (actualMismatches M n z.2 (z.1 :: suffix)).card ≤ r then 1 else 0

def rawFullSurvives {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) : ℝ :=
  if (actualMismatches M (n + 1) z suffix).card ≤ r then 1 else 0

noncomputable def actualExpectedExit {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass M (n + r + 1) z *
    (rawPrefixSurvives M r (n + r) z suffix - rawFullSurvives M r (n + r) z suffix)

def rawOffsetModel {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) : RawModel α where
  law := P
  test _ suffix x _ := decide (x = offsetTarget d fallback suffix)

def rawPairedModel {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) : RawModel α where
  law := P
  test _ _ x y := decide (x = y)

def rawForward {α : Type*} : (n : ℕ) → RawWorld α n → List (α × α)
  | 0, _ => []
  | n + 1, z => rawForward n z.2 ++ [z.1]

def offsetMatches {α : Type*} [DecidableEq α]
    (word : List (α × α)) (d : ℕ) (fallback : α) (i : ℕ) : Bool :=
  decide ((word.getD i (fallback, fallback)).1 =
    (word.getD (i + d) (fallback, fallback)).2)

def pairedMatches {α : Type*} [DecidableEq α]
    (word : List (α × α)) (fallback : α) (i : ℕ) : Bool :=
  decide ((word.getD i (fallback, fallback)).1 =
    (word.getD i (fallback, fallback)).2)

noncomputable def offsetWordExit {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (r n : ℕ)
    (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass (rawOffsetModel P d fallback) (n + r + 1) z *
    (wordSurvives r (n + r) (offsetMatches (rawForward (n + r + 1) z ++ suffix) d fallback) -
      wordSurvives r (n + r + 1) (offsetMatches (rawForward (n + r + 1) z ++ suffix) d fallback))

noncomputable def pairedWordExit {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (fallback : α) (r n : ℕ)
    (suffix : List (α × α)) : ℝ :=
  ∑ z : RawWorld α (n + r + 1), rawMass (rawPairedModel P) (n + r + 1) z *
    (wordSurvives r (n + r) (pairedMatches (rawForward (n + r + 1) z ++ suffix) fallback) -
      wordSurvives r (n + r + 1) (pairedMatches (rawForward (n + r + 1) z ++ suffix) fallback))

noncomputable def rawCandidateExit {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (tailWeight : ι → τ → ℝ)
    (suffix : ι → τ → List (α × α)) (r n : ℕ) : ℝ :=
  ∑ i ∈ U, ∑ t : τ, tailWeight i t * actualExpectedExit (M i) r n (suffix i t)

noncomputable def rawCandidateTransform {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (tailWeight : ℕ → ι → τ → ℝ)
    (suffix : ℕ → ι → τ → List (α × α)) (r : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  rawCandidateExit U M (tailWeight (n + 1)) (suffix (n + 1)) r (n + 1) / normalizer r (n + 1) -
    q * (rawCandidateExit U M (tailWeight n) (suffix n) r n / normalizer r n)
-- END ASSEMBLY DEFINITIONS

theorem sum_raw_succ {α : Type*} [Fintype α] (n : ℕ)
    (f : RawWorld α (n + 1) → ℝ) :
    (∑ z : RawWorld α (n + 1), f z) =
      ∑ x : α, ∑ y : α, ∑ t : RawWorld α n, f ((x, y), t) := by
  classical
  change (∑ z : (α × α) × RawWorld α n, f z) = _
  simp only [Fintype.sum_prod_type (α₁ := α × α) (α₂ := RawWorld α n),
    Fintype.sum_prod_type (α₁ := α) (α₂ := α)]

theorem raw_mass_nonneg {α : Type*} [Fintype α] (M : RawModel α)
    (n : ℕ) (z : RawWorld α n) : 0 ≤ rawMass M n z := by
  induction n with
  | zero => norm_num [rawMass]
  | succ n ih => exact mul_nonneg ((M.law n).nonneg _ _) (ih z.2)

theorem raw_mass_total {α : Type*} [Fintype α] [Nonempty α]
    (M : RawModel α) (n : ℕ) : (∑ z : RawWorld α n, rawMass M n z) = 1 := by
  induction n with
  | zero => simp [RawWorld, rawMass, Fintype.card_unique]
  | succ n ih =>
      rw [sum_raw_succ]
      simp_rw [rawMass, ← Finset.mul_sum, ih, mul_one]
      exact pair_total (M.law n)

theorem actual_mismatches_subset {α : Type*} [Fintype α] (M : RawModel α)
    (n : ℕ) (z : RawWorld α n) (suffix : List (α × α)) :
    actualMismatches M n z suffix ⊆ Finset.range n := by
  induction n generalizing suffix with
  | zero => simp [actualMismatches]
  | succ n ih =>
      intro i hi
      have ht := ih z.2 (z.1 :: suffix)
      cases hb : M.test n suffix z.1.1 z.1.2 with
      | true =>
          have hi' : i ∈ actualMismatches M n z.2 (z.1 :: suffix) := by
            simpa [actualMismatches, hb] using hi
          have hil := Finset.mem_range.mp (ht hi')
          exact Finset.mem_range.mpr (by omega)
      | false =>
          have hi' : i ∈ insert n (actualMismatches M n z.2 (z.1 :: suffix)) := by
            simpa [actualMismatches, hb] using hi
          rcases Finset.mem_insert.mp hi' with rfl | hi'
          · simp
          · have hil := Finset.mem_range.mp (ht hi')
            exact Finset.mem_range.mpr (by omega)

theorem mask_event_split (i : ℕ) (A B : Finset ℕ) (b : Bool) (hiB : i ∉ B) :
    (if (if b then B else insert i B) = A then (1 : ℝ) else 0) =
      (if i ∈ A then (if b then 0 else 1) else (if b then 1 else 0)) *
        (if B = A.erase i then 1 else 0) := by
  classical
  by_cases hiA : i ∈ A
  · have hinsert : insert i B = A ↔ B = A.erase i := by
      constructor
      · intro h
        have he := congrArg (fun T : Finset ℕ => T.erase i) h
        simpa [hiB] using he
      · intro h
        rw [h, Finset.insert_erase hiA]
    have hne : B ≠ A := by intro h; subst A; exact hiB hiA
    cases b <;> simp [hiA, hinsert, hne]
  · have hne : insert i B ≠ A := by
      intro h
      apply hiA
      rw [← h]
      simp
    cases b <;> simp [hiA, hne, Finset.erase_eq_of_notMem hiA]

/-- Full probability law of the mismatch set computed from the actual sampled symbols.
Neither a program-event equivalence nor an exit-law hypothesis is assumed. -/
theorem actual_mask_distribution {α : Type*} [Fintype α] (M : RawModel α) (p : ℝ)
    (hrows : RawRows M p) (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if actualMismatches M n z suffix = A then 1 else 0)) =
      p ^ (n - A.card) * (1 - p) ^ A.card := by
  classical
  induction n generalizing A suffix with
  | zero =>
      have he : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
      subst A
      simp [RawWorld, rawMass, actualMismatches, Fintype.card_unique]
  | succ n ih =>
      have hErase : A.erase n ⊆ Finset.range n := by
        intro i hi
        have hiA := (Finset.mem_erase.mp hi).2
        have hin := (Finset.mem_erase.mp hi).1
        have hil := Finset.mem_range.mp (hA hiA)
        exact Finset.mem_range.mpr (by omega)
      let c : α → α → ℝ := fun x y =>
        if n ∈ A then (if M.test n suffix x y then 0 else 1)
        else (if M.test n suffix x y then 1 else 0)
      have hevent (x y : α) (t : RawWorld α n) :
          (if actualMismatches M (n + 1) ((x, y), t) suffix = A then (1 : ℝ) else 0) =
            c x y * (if actualMismatches M n t ((x, y) :: suffix) = A.erase n then 1 else 0) := by
        have hnot : n ∉ actualMismatches M n t ((x, y) :: suffix) := by
          intro hn
          have hh := actual_mismatches_subset M n t ((x, y) :: suffix) hn
          simpa using hh
        exact mask_event_split n A _ _ hnot
      have hrow : (∑ x : α, ∑ y : α, (M.law n).mass x y * c x y) =
          if n ∈ A then 1 - p else p := by
        by_cases hnA : n ∈ A
        · simpa [c, hnA] using (hrows n suffix).2
        · simpa [c, hnA] using (hrows n suffix).1
      calc
        (∑ z : RawWorld α (n + 1), rawMass M (n + 1) z *
            (if actualMismatches M (n + 1) z suffix = A then 1 else 0)) =
          ∑ x : α, ∑ y : α, (M.law n).mass x y * c x y *
            (∑ t : RawWorld α n, rawMass M n t *
              (if actualMismatches M n t ((x, y) :: suffix) = A.erase n then 1 else 0)) := by
          rw [sum_raw_succ]
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          rw [hevent]
          simp only [rawMass]
          ring
        _ = (if n ∈ A then 1 - p else p) *
            (p ^ (n - (A.erase n).card) * (1 - p) ^ (A.erase n).card) := by
          simp_rw [ih (A.erase n) hErase]
          simp only [← Finset.sum_mul, hrow]
        _ = p ^ (n + 1 - A.card) * (1 - p) ^ A.card := by
          by_cases hnA : n ∈ A
          · have hc := Finset.card_erase_add_one hnA
            have he : n + 1 - A.card = n - (A.erase n).card := by omega
            rw [if_pos hnA, he, ← hc, pow_succ]
            ring
          · have hsub : A ⊆ Finset.range n := by
              intro i hi
              have hiN := Finset.mem_range.mp (hA hi)
              have hine : i ≠ n := by intro he; subst i; exact hnA hi
              exact Finset.mem_range.mpr (by omega)
            have hc : A.card ≤ n := by
              simpa using Finset.card_le_card hsub
            have he : n + 1 - A.card = (n - A.card) + 1 := by omega
            rw [if_neg hnA, Finset.erase_eq_of_notMem hnA, he, pow_succ]
            ring

theorem mask_card_partition (n r : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.range n) :
    (if A.card = r then (1 : ℝ) else 0) =
      ∑ B ∈ (Finset.range n).powersetCard r, if A = B then 1 else 0 := by
  classical
  have hmem : A ∈ (Finset.range n).powersetCard r ↔ A.card = r := by
    simp [Finset.mem_powersetCard, hA]
  simp [hmem]

theorem actual_count_distribution {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (n r : ℕ)
    (suffix : List (α × α)) :
    (∑ z : RawWorld α n, rawMass M n z *
      (if (actualMismatches M n z suffix).card = r then 1 else 0)) =
      ∑ A ∈ (Finset.range n).powersetCard r,
        p ^ (n - A.card) * (1 - p) ^ A.card := by
  classical
  have hp (z : RawWorld α n) := mask_card_partition n r
    (actualMismatches M n z suffix) (actual_mismatches_subset M n z suffix)
  simp_rw [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  exact actual_mask_distribution M p hrows n A (Finset.mem_powersetCard.mp hA).1 suffix

theorem actual_exit_indicator {α : Type*} [Fintype α] (M : RawModel α)
    (r n : ℕ) (z : RawWorld α (n + 1)) (suffix : List (α × α)) :
    rawPrefixSurvives M r n z suffix - rawFullSurvives M r n z suffix =
      (if M.test n suffix z.1.1 z.1.2 then 0 else 1) *
        (if (actualMismatches M n z.2 (z.1 :: suffix)).card = r then 1 else 0) := by
  have hn : n ∉ actualMismatches M n z.2 (z.1 :: suffix) := by
    intro h
    have hh := actual_mismatches_subset M n z.2 (z.1 :: suffix) h
    simpa using hh
  cases hb : M.test n suffix z.1.1 z.1.2 with
  | true => simp [rawPrefixSurvives, rawFullSurvives, actualMismatches, hb]
  | false =>
      simp only [rawPrefixSurvives, rawFullSurvives, actualMismatches, hb,
        Bool.false_eq_true, if_false, Finset.card_insert_of_notMem hn, one_mul]
      split_ifs <;> simp_all <;> omega

/-- The missing assembly: expected exit of the actual prefix survival indicators,
evaluated on the SAME product-distributed sampled string, equals the prefixMass law.
Only one-site row probabilities are assumed, not any mismatch-set or exit law. -/
theorem actual_expected_exit {α : Type*} [Fintype α]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (r n : ℕ)
    (suffix : List (α × α)) :
    actualExpectedExit M r n suffix = prefixMass r n p := by
  classical
  unfold actualExpectedExit
  rw [sum_raw_succ]
  simp_rw [actual_exit_indicator]
  calc
    (∑ x : α, ∑ y : α, ∑ t : RawWorld α (n + r),
      rawMass M (n + r + 1) ((x, y), t) *
        ((if M.test (n + r) suffix x y then 0 else 1) *
          (if (actualMismatches M (n + r) t ((x, y) :: suffix)).card = r then 1 else 0))) =
      ∑ x : α, ∑ y : α, (M.law (n + r)).mass x y *
        (if M.test (n + r) suffix x y then 0 else 1) *
          (∑ t : RawWorld α (n + r), rawMass M (n + r) t *
            (if (actualMismatches M (n + r) t ((x, y) :: suffix)).card = r then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [rawMass]
      ring
    _ = (1 - p) * (∑ A ∈ (Finset.range (n + r)).powersetCard r,
          p ^ (n + r - A.card) * (1 - p) ^ A.card) := by
      simp_rw [actual_count_distribution M p hrows]
      simp only [← Finset.sum_mul, (hrows (n + r) suffix).2]
    _ = prefixMass r n p := by
      unfold prefixMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      rw [pow_succ]
      ring

theorem raw_offset_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) :
    RawRows (rawOffsetModel P d fallback) (background α) := by
  intro i suffix
  constructor
  · simpa [rawOffsetModel, mark] using foreign_match_row (P i) (offsetTarget d fallback suffix)
  · have h := foreign_balanced (P i) (offsetTarget d fallback) false suffix
    simpa [foreign, rawOffsetModel, mark] using h

theorem raw_paired_rows {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p) :
    RawRows (rawPairedModel P) p := by
  intro i suffix
  constructor
  · simpa [rawPairedModel, mark, hp i] using paired_match_row (P i)
  · have h := paired_balanced (P i) false suffix
    simpa [paired, rawPairedModel, mark, hp i] using h

theorem actual_offset_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (r n : ℕ)
    (suffix : List (α × α)) :
    actualExpectedExit (rawOffsetModel P d fallback) r n suffix =
      prefixMass r n (background α) := by
  exact actual_expected_exit _ _ (raw_offset_rows P d fallback) r n suffix

theorem actual_paired_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p)
    (r n : ℕ) (suffix : List (α × α)) :
    actualExpectedExit (rawPairedModel P) r n suffix = prefixMass r n p := by
  exact actual_expected_exit _ _ (raw_paired_rows P p hp) r n suffix

theorem raw_forward_length {α : Type*} (n : ℕ) (z : RawWorld α n) :
    (rawForward n z).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rawForward, ih]

theorem raw_forward_suffix {α : Type*} (n : ℕ) (z : RawWorld α (n + 1))
    (suffix : List (α × α)) :
    rawForward (n + 1) z ++ suffix = rawForward n z.2 ++ (z.1 :: suffix) := by
  simp [rawForward, List.append_assoc]

theorem mismatch_set_succ (baseMatches : ℕ → Bool) (n : ℕ) :
    mismatchSet baseMatches (n + 1) =
      if baseMatches n then mismatchSet baseMatches n else insert n (mismatchSet baseMatches n) := by
  unfold mismatchSet
  rw [Finset.range_add_one, Finset.filter_insert]
  cases baseMatches n <;> simp

theorem raw_head_coordinate {α : Type*} (n : ℕ) (z : RawWorld α (n + 1))
    (suffix : List (α × α)) (fallback : α) :
    (rawForward (n + 1) z ++ suffix).getD n (fallback, fallback) = z.1 := by
  rw [raw_forward_suffix, List.getD_append_right]
  · simp [raw_forward_length]
  · simp [raw_forward_length]

theorem raw_offset_coordinate {α : Type*} (n : ℕ) (z : RawWorld α (n + 1))
    (suffix : List (α × α)) (d : ℕ) (fallback : α) (hd : 0 < d) :
    (rawForward (n + 1) z ++ suffix).getD (n + d) (fallback, fallback) =
      suffix.getD (d - 1) (fallback, fallback) := by
  rw [raw_forward_suffix, List.getD_append_right]
  · simp only [raw_forward_length, Nat.add_sub_cancel_left]
    cases d with
    | zero => omega
    | succ d => simp
  · simp [raw_forward_length]

/-- The recursively computed mismatch set is literally the offset substring event
in the forward raw sequence.  The supplied tail is long enough to avoid padding. -/
theorem actual_offset_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (n : ℕ) (z : RawWorld α n) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    actualMismatches (rawOffsetModel P d fallback) n z suffix =
      mismatchSet (offsetMatches (rawForward n z ++ suffix) d fallback) n := by
  induction n generalizing suffix with
  | zero => simp [actualMismatches, mismatchSet]
  | succ n ih =>
      have ht := ih z.2 (z.1 :: suffix) (by simp only [List.length_cons]; omega)
      have hflag : offsetMatches (rawForward (n + 1) z ++ suffix) d fallback n =
          decide (z.1.1 = offsetTarget d fallback suffix) := by
        unfold offsetMatches offsetTarget
        rw [raw_head_coordinate, raw_offset_coordinate n z suffix d fallback hd]
      simp only [actualMismatches]
      rw [ht, ← raw_forward_suffix, mismatch_set_succ, hflag]
      simp [rawOffsetModel]

theorem actual_paired_mismatches {α : Type*} [Fintype α] [DecidableEq α]
    (P : ℕ → PairLaw α) (fallback : α) (n : ℕ) (z : RawWorld α n)
    (suffix : List (α × α)) :
    actualMismatches (rawPairedModel P) n z suffix =
      mismatchSet (pairedMatches (rawForward n z ++ suffix) fallback) n := by
  induction n generalizing suffix with
  | zero => simp [actualMismatches, mismatchSet]
  | succ n ih =>
      have ht := ih z.2 (z.1 :: suffix)
      have hflag : pairedMatches (rawForward (n + 1) z ++ suffix) fallback n =
          decide (z.1.1 = z.1.2) := by
        unfold pairedMatches
        rw [raw_head_coordinate]
      simp only [actualMismatches]
      rw [ht, ← raw_forward_suffix, mismatch_set_succ, hflag]
      simp [rawPairedModel]

/-- End-to-end raw-string law: both ordinary word survival indicators are evaluated
on the same product-distributed raw string, and every compared index exists. -/
theorem offset_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (d : ℕ) (fallback : α) (hd : 0 < d)
    (r n : ℕ) (suffix : List (α × α)) (hlen : d ≤ suffix.length) :
    offsetWordExit P d fallback r n suffix = prefixMass r n (background α) := by
  rw [← actual_offset_exit P d fallback r n suffix]
  unfold offsetWordExit actualExpectedExit
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  unfold rawPrefixSurvives rawFullSurvives wordSurvives
  rw [actual_offset_mismatches P d fallback hd (n + r) z.2 (z.1 :: suffix)
        (by simp only [List.length_cons]; omega),
      actual_offset_mismatches P d fallback hd (n + r + 1) z suffix hlen,
      ← raw_forward_suffix]

theorem paired_word_exit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : ℕ → PairLaw α) (p : ℝ) (hp : ∀ i, matchProbability (P i) = p)
    (fallback : α) (r n : ℕ) (suffix : List (α × α)) :
    pairedWordExit P fallback r n suffix = prefixMass r n p := by
  rw [← actual_paired_exit P p hp r n suffix]
  unfold pairedWordExit actualExpectedExit
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  unfold rawPrefixSurvives rawFullSurvives wordSurvives
  rw [actual_paired_mismatches P fallback (n + r) z.2 (z.1 :: suffix),
      actual_paired_mismatches P fallback (n + r + 1) z suffix,
      ← raw_forward_suffix]

/-- Averaging over an arbitrary finite law of the later raw symbols preserves the
exit law, because the conditional raw-prefix expectation is suffix-independent. -/
theorem averaged_actual_exit {α τ : Type*} [Fintype α] [Fintype τ]
    (M : RawModel α) (p : ℝ) (hrows : RawRows M p) (weight : τ → ℝ)
    (hweight : (∑ t : τ, weight t) = 1) (suffix : τ → List (α × α)) (r n : ℕ) :
    (∑ t : τ, weight t * actualExpectedExit M r n (suffix t)) = prefixMass r n p := by
  simp_rw [actual_expected_exit M p hrows]
  rw [← Finset.sum_mul, hweight, one_mul]

/-- Finite candidate grouping is now applied to actual sampled-symbol expectations.
Candidate marginals may overlap in any common joint experiment: only linearity is
used, and no independence between candidates is required. -/
theorem actual_candidates_exit {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ι → τ → ℝ)
    (hweight : ∀ i ∈ U, (∑ t : τ, tailWeight i t) = 1)
    (suffix : ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateExit U M tailWeight suffix r n =
      expectedExit r n q 0 (U.image p) (fun x => ((U.filter (fun i => p i = x)).card : ℝ)) := by
  classical
  unfold rawCandidateExit
  calc
    (∑ i ∈ U, ∑ t : τ, tailWeight i t * actualExpectedExit (M i) r n (suffix i t)) =
        ∑ i ∈ U, prefixMass r n (p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact averaged_actual_exit (M i) (p i) (hrows i hi) (tailWeight i)
        (hweight i hi) (suffix i) r n
    _ = _ := by
      rw [group_candidate_rates U p (prefixMass r n)]
      simp [expectedExit]

/-- End-to-end finite candidate moment transform, with the raw product laws and
the actual mismatch events in the left side.  No survival-exit identities are
assumed.  Background-rate and perfect-match atoms receive zero filtered weight. -/
theorem actual_candidates_transform {α ι τ : Type*} [Fintype α] [Fintype τ]
    (U : Finset ι) (M : ι → RawModel α) (p : ι → ℝ)
    (hrows : ∀ i ∈ U, RawRows (M i) (p i)) (tailWeight : ℕ → ι → τ → ℝ)
    (hweight : ∀ k i, i ∈ U → (∑ t : τ, tailWeight k i t) = 1)
    (suffix : ℕ → ι → τ → List (α × α)) (r n : ℕ) (q : ℝ) :
    rawCandidateTransform U M tailWeight suffix r q n =
      moment (U.image p)
        (filteredWeight r q (fun x => ((U.filter (fun i => p i = x)).card : ℝ))) n := by
  unfold rawCandidateTransform
  rw [actual_candidates_exit U M p hrows (tailWeight (n + 1)) (hweight (n + 1))
        (suffix (n + 1)) r (n + 1) q,
      actual_candidates_exit U M p hrows (tailWeight n) (hweight n) (suffix n) r n q,
      expected_exit_normalized, expected_exit_normalized]
  exact transform_is_moment r n q 0 (U.image p)
    (fun x => ((U.filter (fun i => p i = x)).card : ℝ))

end MismatchSurvival
