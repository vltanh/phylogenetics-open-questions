import SequenceRebirth.SubsequenceDefs

/-! Exact all-size subsequence likelihood and finite probability normalization.
These are source-reviewed drafts; no Lean compilation is asserted. -/

namespace SequenceRebirth

open scoped BigOperators Classical

variable {α β : Type*}

theorem wordSum_zero [Fintype β] (m : ℕ) :
    wordSum m (fun _ : List β => (0 : ℝ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wordSum, ih]

theorem wordSum_add [Fintype β] (m : ℕ) (f g : List β → ℝ) :
    wordSum m (fun y => f y + g y) = wordSum m f + wordSum m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum]
    simp_rw [ih]
    exact Finset.sum_add_distrib

theorem wordSum_scale [Fintype β] (m : ℕ) (c : ℝ) (f : List β → ℝ) :
    wordSum m (fun y => c * f y) = c * wordSum m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum]
    simp_rw [ih]
    exact (Finset.mul_sum _ _ _).symm

theorem wordSum_congr [Fintype β] (m : ℕ) (f g : List β → ℝ)
    (h : ∀ y, y.length = m → f y = g y) : wordSum m f = wordSum m g := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    simp only [wordSum]
    apply Finset.sum_congr rfl
    intro b hb
    apply ih
    intro y hy
    exact h (b :: y) (by simp [hy])

theorem wordSum_nonneg [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ y, y.length = m → 0 ≤ f y) : 0 ≤ wordSum m f := by
  induction m generalizing f with
  | zero => exact h [] rfl
  | succ m ih =>
    apply Finset.sum_nonneg
    intro b hb
    apply ih
    intro y hy
    exact h (b :: y) (by simp [hy])

theorem wordSum_term_le [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ z, z.length = m → 0 ≤ f z) (y : List β) (hy : y.length = m) :
    f y ≤ wordSum m f := by
  induction m generalizing f y with
  | zero =>
    have hnil : y = [] := List.length_eq_zero_iff.mp hy
    subst y
    exact le_rfl
  | succ m ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      have hy' : y.length = m := by simpa using hy
      have hb : f (b :: y) ≤ wordSum m (fun z => f (b :: z)) :=
        ih _ (fun z hz => h (b :: z) (by simp [hz])) y hy'
      apply hb.trans
      change wordSum m (fun z => f (b :: z)) ≤ ∑ c : β, wordSum m (fun z => f (c :: z))
      apply Finset.single_le_sum (f := fun c : β => wordSum m (fun z => f (c :: z)))
      · intro c hc
        apply wordSum_nonneg
        intro z hz
        exact h (c :: z) (by simp [hz])
      · exact Finset.mem_univ b

theorem subselections_length (x : List α) (m : ℕ) :
    (subselections x m).length = x.length.choose m := by
  induction x generalizing m with
  | nil => cases m <;> simp [subselections]
  | cons a x ih =>
    cases m with
    | zero => simp [subselections]
    | succ m => simp [subselections, ih, Nat.choose_succ_succ, Nat.add_comm]

theorem subselections_member_length (x : List α) (m : ℕ) (z : List α)
    (hz : z ∈ subselections x m) : z.length = m := by
  induction x generalizing m z with
  | nil =>
    cases m with
    | zero =>
      have hz' : z = [] := by simpa [subselections] using hz
      simp [hz']
    | succ m => simp [subselections] at hz
  | cons a x ih =>
    cases m with
    | zero =>
      have hz' : z = [] := by simpa [subselections] using hz
      simp [hz']
    | succ m =>
      simp only [subselections, List.mem_append, List.mem_map] at hz
      rcases hz with hz | ⟨u, hu, rfl⟩
      · exact ih _ _ hz
      · simpa using congrArg Nat.succ (ih _ _ hu)

theorem subselections_self (x : List α) : subselections x x.length = [x] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    change subselections x (x.length + 1) ++
      (subselections x x.length).map (List.cons a) = [a :: x]
    have hz : subselections x (x.length + 1) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [subselections_length, Nat.choose_succ_self]
    simp only [hz, ih, List.map_cons, List.map_nil, List.nil_append]

theorem subseqScore_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (y : List β) : 0 ≤ subseqScore P x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [subseqScore]
  | cons a x ih =>
    cases y with
    | nil => simp [subseqScore]
    | cons b y => exact add_nonneg (ih _) (mul_nonneg (hP _ _) (ih _))

theorem subseqScore_eq_selection_sum (P : α → β → ℝ)
    (x : List α) (y : List β) :
    subseqScore P x y =
      ((subselections x y.length).map (fun z => alignedEmission P z y)).sum := by
  induction x generalizing y with
  | nil => cases y <;> simp [subseqScore, subselections, alignedEmission]
  | cons a x ih =>
    cases y with
    | nil => simp [subseqScore, subselections, alignedEmission]
    | cons b y =>
      simp only [subseqScore, List.length_cons, subselections,
        List.map_append, List.sum_append, List.map_map, Function.comp_def, alignedEmission]
      rw [List.sum_map_mul_left, ih (b :: y), ih y]
      rfl

theorem subseqScore_zero_of_longer (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length < y.length) : subseqScore P x y = 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [subseqScore]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have h₁ : x.length < (b :: y).length := by
        simp only [List.length_cons] at h ⊢
        omega
      have h₂ : x.length < y.length := by
        simp only [List.length_cons] at h
        omega
      simp only [subseqScore, ih _ h₁, ih _ h₂, mul_zero, add_zero]

theorem subseqScore_full_length (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length = y.length) :
    subseqScore P x y = alignedEmission P x y := by
  rw [subseqScore_eq_selection_sum, ← h, subselections_self]
  simp

theorem alignedEmission_identity [DecidableEq α] (x y : List α) :
    alignedEmission (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  induction x generalizing y with
  | nil => cases y <;> simp [alignedEmission]
  | cons a x ih =>
    cases y with
    | nil => simp [alignedEmission]
    | cons b y =>
      by_cases hab : a = b
      · subst b
        simp [alignedEmission, ih]
      · simp [alignedEmission, hab]

theorem subseqScore_identity_full [DecidableEq α] (x y : List α)
    (h : x.length = y.length) :
    subseqScore (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  rw [subseqScore_full_length _ x y h, alignedEmission_identity]

theorem subseqScore_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) :
    wordSum m (subseqScore P x) = (x.length.choose m : ℝ) := by
  induction x generalizing m with
  | nil =>
    cases m with
    | zero => simp [wordSum, subseqScore]
    | succ m => simp [wordSum, subseqScore, wordSum_zero]
  | cons a x ih =>
    cases m with
    | zero => simp [wordSum, subseqScore]
    | succ m =>
      change (∑ b : β, wordSum m (fun y =>
        subseqScore P x (b :: y) + P a b * subseqScore P x y)) =
          ((x.length + 1).choose (m + 1) : ℝ)
      calc
        _ = (∑ b : β, wordSum m (fun y => subseqScore P x (b :: y))) +
              ∑ b : β, P a b * wordSum m (subseqScore P x) := by
                simp only [wordSum_add, wordSum_scale, Finset.sum_add_distrib]
        _ = wordSum (m + 1) (subseqScore P x) +
              (∑ b : β, P a b) * wordSum m (subseqScore P x) := by
                simp only [wordSum, Finset.sum_mul]
        _ = (x.length.choose (m + 1) : ℝ) + (x.length.choose m : ℝ) := by
              rw [hP a, one_mul, ih, ih]
        _ = ((x.length + 1).choose (m + 1) : ℝ) := by
              rw [Nat.choose_succ_succ, Nat.cast_add]
              ring

theorem subseqLaw_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (m : ℕ) (y : List β) : 0 ≤ subseqLaw P x m y := by
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (subseqScore_nonneg P hP x y)

theorem subseqLaw_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (subseqLaw P x m) = 1 := by
  unfold subseqLaw
  rw [wordSum_scale, subseqScore_word_mass P hP]
  have hc : (x.length.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hm))
  exact inv_mul_cancel₀ hc

theorem subseqLaw_le_one [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) (y : List β) (hy : y.length = m) :
    subseqLaw P x m y ≤ 1 := by
  calc
    _ ≤ wordSum m (subseqLaw P x m) :=
      wordSum_term_le m _ (fun z _ => subseqLaw_nonneg P hP x m z) y hy
    _ = 1 := subseqLaw_word_mass P hrow x m hm

theorem singleDeletions_length (x : List α) : (singleDeletions x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [singleDeletions, ih]

theorem list_sum_ones (x : List α) : (x.map (fun _ => (1 : ℝ))).sum = (x.length : ℝ) := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih, Nat.cast_add, add_comm]

theorem singleDeletion_score_sum (P : α → β → ℝ) (x : List α) (y : List β) :
    ((singleDeletions x).map (fun z => subseqScore P z y)).sum =
      ((x.length : ℝ) - (y.length : ℝ)) * subseqScore P x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [singleDeletions, subseqScore]
  | cons a x ih =>
    cases y with
    | nil =>
      simp only [subseqScore, List.length_nil, Nat.cast_zero, sub_zero, mul_one]
      rw [list_sum_ones, singleDeletions_length]
    | cons b y =>
      simp only [singleDeletions, List.map_cons, List.sum_cons, List.map_map,
        Function.comp_def, subseqScore, List.sum_map_add, List.sum_map_mul_left]
      rw [ih (b :: y), ih y]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

theorem killedWordKernel_length_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (killedWordKernel P R x) = R m := by
  calc
    _ = wordSum m (fun y => R m * subseqLaw P x m y) := by
          apply wordSum_congr
          intro y hy
          simp [killedWordKernel, hy]
    _ = R m * wordSum m (subseqLaw P x m) := wordSum_scale _ _ _
    _ = R m := by rw [subseqLaw_word_mass P hP x m hm, mul_one]

theorem killedWordKernel_total_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ) (x : List α) :
    (∑ m ∈ Finset.range (x.length + 1), wordSum m (killedWordKernel P R x)) =
      ∑ m ∈ Finset.range (x.length + 1), R m := by
  apply Finset.sum_congr rfl
  intro m hm
  exact killedWordKernel_length_mass P hP R x m (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hm))

theorem killedWordKernel_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β) :
    0 ≤ killedWordKernel P R x y := by
  exact mul_nonneg (hR _) (subseqLaw_nonneg P hP x y.length y)

theorem killedWordKernel_le_length [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β)
    (hy : y.length ≤ x.length) : killedWordKernel P R x y ≤ R y.length := by
  exact (mul_le_mul_of_nonneg_left
    (subseqLaw_le_one P hP hrow x y.length hy y rfl) (hR _)).trans_eq (mul_one _)

theorem iidWordWeight_nonneg (π : β → ℝ) (hπ : ∀ b, 0 ≤ π b) (y : List β) :
    0 ≤ iidWordWeight π y := by
  induction y with
  | nil => exact zero_le_one
  | cons b y ih => exact mul_nonneg (hπ b) ih

theorem iidWordWeight_mass [Fintype β] (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (m : ℕ) : wordSum m (iidWordWeight π) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (∑ b : β, wordSum m (fun y => π b * iidWordWeight π y)) = 1
    simp_rw [wordSum_scale, ih, mul_one]
    exact hπ

theorem iidWordWeight_le_one [Fintype β] (π : β → ℝ)
    (hπ : ∀ b, 0 ≤ π b) (hrow : ∑ b : β, π b = 1) (y : List β) :
    iidWordWeight π y ≤ 1 := by
  calc
    _ ≤ wordSum y.length (iidWordWeight π) :=
      wordSum_term_le _ _ (fun z _ => iidWordWeight_nonneg π hπ z) y rfl
    _ = 1 := iidWordWeight_mass π hrow _

/-- Averaging the actual subsequence DP over iid ancestors preserves iid output
letters and counts every possible set of surviving positions. -/
theorem iid_input_subseqScore [Fintype α] (π : α → ℝ) (ν : β → ℝ)
    (P : α → β → ℝ) (hπ : ∑ a : α, π a = 1)
    (hmap : ∀ b, ∑ a : α, π a * P a b = ν b) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * subseqScore P x y) =
      (n.choose y.length : ℝ) * iidWordWeight ν y := by
  induction n generalizing y with
  | zero => cases y <;> simp [wordSum, iidWordWeight, subseqScore]
  | succ n ih =>
    cases y with
    | nil =>
      simpa only [subseqScore, mul_one, List.length_nil, Nat.choose_zero_right,
        Nat.cast_one, iidWordWeight, one_mul] using iidWordWeight_mass π hπ (n + 1)
    | cons b y =>
      change (∑ a : α, wordSum n (fun x =>
        (π a * iidWordWeight π x) *
          (subseqScore P x (b :: y) + P a b * subseqScore P x y))) =
        ((n + 1).choose (y.length + 1) : ℝ) * (ν b * iidWordWeight ν y)
      have hsplit (a : α) :
          wordSum n (fun x => (π a * iidWordWeight π x) *
            (subseqScore P x (b :: y) + P a b * subseqScore P x y)) =
          π a * wordSum n (fun x => iidWordWeight π x * subseqScore P x (b :: y)) +
            (π a * P a b) * wordSum n (fun x => iidWordWeight π x * subseqScore P x y) := by
        rw [← wordSum_scale, ← wordSum_scale, ← wordSum_add]
        apply congrArg (wordSum n)
        funext x
        ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hπ, hmap b,
        one_mul, ih (b :: y), ih y]
      simp only [List.length_cons, iidWordWeight, Nat.choose_succ_succ, Nat.cast_add]
      ring

theorem equilibriumWordMass_length_mass [Fintype β] (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (m : ℕ) :
    wordSum m (equilibriumWordMass p π) = p m := by
  calc
    _ = wordSum m (fun y => p m * iidWordWeight π y) := by
          apply wordSum_congr
          intro y hy
          simp [equilibriumWordMass, hy]
    _ = p m * wordSum m (iidWordWeight π) := wordSum_scale _ _ _
    _ = p m := by rw [iidWordWeight_mass π hπ, mul_one]

theorem equilibriumWordMass_hasSum [Fintype β] (p : ℕ → ℝ) (hp : HasSum p 1)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) :
    HasSum (fun m => wordSum m (equilibriumWordMass p π)) 1 := by
  simpa only [equilibriumWordMass_length_mass p π hπ] using hp

theorem insertionPreimages_length (b : β) (y : List β) :
    (insertionPreimages b y).length = y.length + 1 := by
  induction y with
  | nil => rfl
  | cons c y ih => simp [insertionPreimages, ih]

theorem insertionPreimages_iid_weight (π : β → ℝ) (b : β) (y : List β) :
    ((insertionPreimages b y).map (iidWordWeight π)).sum =
      (y.length + 1 : ℝ) * π b * iidWordWeight π y := by
  induction y with
  | nil => simp [insertionPreimages, iidWordWeight]
  | cons c y ih =>
    simp only [insertionPreimages, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, iidWordWeight, List.sum_map_mul_left]
    rw [ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem iidDeletionIncoming_eq [Fintype β] (death : ℝ) (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (y : List β) :
    iidDeletionIncoming death p π y =
      death * (y.length + 1) * p (y.length + 1) * iidWordWeight π y := by
  unfold iidDeletionIncoming
  simp_rw [insertionPreimages_iid_weight]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hπ]
  ring

theorem iid_word_balance [Fintype β] (death kappa : ℝ) (p q : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (hbalance : ∀ n, death * (n + 1) * p (n + 1) - death * n * p n +
      kappa * p n - q n * p n = 0) (y : List β) :
    iidDeletionIncoming death p π y - death * y.length * equilibriumWordMass p π y +
      kappa * equilibriumWordMass p π y - q y.length * equilibriumWordMass p π y = 0 := by
  rw [iidDeletionIncoming_eq death p π hπ]
  simp only [equilibriumWordMass]
  calc
    _ = (death * (y.length + 1) * p (y.length + 1) - death * y.length * p y.length +
        kappa * p y.length - q y.length * p y.length) * iidWordWeight π y := by ring
    _ = 0 := by rw [hbalance, zero_mul]

end SequenceRebirth
