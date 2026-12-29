import PIPLength.Defs

namespace PIPLength

noncomputable section

theorem matching_card_le {n : ℕ} {s : Matching} (hs : IsMatching n s) :
    s.card ≤ n := by
  classical
  have hinj : Set.InjOn Prod.fst (↑s : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    have h₁ := (hs.2 a ha b hb).mpr
    have h₂ := (hs.2 b hb a ha).mpr
    have he : a.2 = b.2 := by omega
    exact Prod.ext hab he
  have hsub : s.image Prod.fst ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (hs.1 a ha).1
  calc
    s.card = (s.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

theorem diagonal_valid (n p : ℕ) (hp : p ≤ n) : IsMatching n (diagonal p) := by
  classical
  constructor
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    exact ⟨lt_of_lt_of_le hi' hp, lt_of_lt_of_le hi' hp⟩
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    rfl

theorem diagonal_card (p : ℕ) : (diagonal p).card = p := by
  classical
  have hi : Function.Injective (fun i : ℕ => (i, i)) := by
    intro i j h
    exact congrArg Prod.fst h
  unfold diagonal
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

theorem endpoint_valid (n : ℕ) (hn : 1 ≤ n) :
    IsMatching n {endpoint n} := by
  constructor
  · intro a ha
    have ha' : a = endpoint n := Finset.mem_singleton.mp ha
    subst a
    simp only [endpoint]
    omega
  · intro a ha b hb
    have ha' := Finset.mem_singleton.mp ha
    have hb' := Finset.mem_singleton.mp hb
    subst a
    subst b
    simp

theorem letters_equal_iff {n i j : ℕ} (hn : 1 ≤ n) :
    leftLetter i = rightLetter n j ↔ (i, j) = endpoint n := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j + 1 = n
    · have hj' : j = n - 1 := by omega
      simp [leftLetter, rightLetter, hj, endpoint, hj']
      omega
    · have hj' : j ≠ n - 1 := by omega
      simp [leftLetter, rightLetter, hj, endpoint, hj']
  · by_cases hj : j + 1 = n <;>
      simp [leftLetter, hi, rightLetter, hj, endpoint]

theorem endpoint_forces_singleton {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) (he : endpoint n ∈ s) : s = {endpoint n} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨he, ?_⟩
  intro a ha
  have hb := hs.1 a ha
  have ho₁ := hs.2 (endpoint n) he a ha
  have ho₂ := hs.2 a ha (endpoint n) he
  simp only [endpoint] at ho₁ ho₂
  have hfst : a.1 = 0 := by omega
  have hsnd : a.2 = n - 1 := by omega
  exact Prod.ext hfst hsnd

theorem identities_classification {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) :
    identities n s = if s = {endpoint n} then 1 else 0 := by
  classical
  by_cases he : endpoint n ∈ s
  · have hs' := endpoint_forces_singleton hn hs he
    subst s
    simp only [identities, Finset.filter_singleton]
    have heq := (letters_equal_iff (i := 0) (j := n - 1) hn).2 rfl
    simpa only [endpoint, heq, if_pos, Finset.card_singleton]
  · have hempty : s.filter (fun a => leftLetter a.1 = rightLetter n a.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨has, hletter⟩
      have hae : a = endpoint n := by simpa only [Prod.eta] using (letters_equal_iff hn).mp hletter
      subst a
      exact he has
    have hs' : s ≠ {endpoint n} := by
      intro h
      apply he
      simp [h]
    simp [identities, hempty, hs']

theorem identities_zero_of_card_ne_one {n : ℕ} {s : Matching} (hn : 1 ≤ n)
    (hs : IsMatching n s) (hp : s.card ≠ 1) : identities n s = 0 := by
  rw [identities_classification hn hs]
  have hne : s ≠ {endpoint n} := by
    intro h
    apply hp
    simp [h]
  simp [hne]

theorem identity_power_le {n : ℕ} {s : Matching} {R : ℝ} (hn : 1 ≤ n)
    (hs : IsMatching n s) (hR : 1 ≤ R) : R ^ identities n s ≤ R := by
  rw [identities_classification hn hs]
  split_ifs
  · simp
  · simpa using hR

theorem product_indicator {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] (R : ℝ) :
    (∏ i ∈ s, if P i then R else 1) = R ^ (s.filter P).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hP : P a
    · simp [Finset.filter_insert, ha, hP, ih, pow_succ, mul_comm]
    · simp [Finset.filter_insert, ha, hP, ih]

theorem matching_score_factorization {n : ℕ} {s : Matching} (hs : IsMatching n s)
    (g R : ℝ) : matchingScore n g R s = g ^ (2 * n) * normalizedScore n R s := by
  classical
  have hcard := matching_card_le hs
  have hexp : 2 * (n - s.card) + 2 * s.card = 2 * n := by omega
  have hprod : (∏ a ∈ s, pairWeight g R n a.1 a.2) =
      (g ^ 2) ^ s.card * R ^ identities n s := by
    simp only [pairWeight, Finset.prod_mul_distrib, Finset.prod_const,
      product_indicator, identities]
  unfold matchingScore normalizedScore
  rw [hprod, ← mul_assoc, ← pow_mul, ← pow_add, hexp]
  ring

theorem profile_upper {n p : ℕ} {s : Matching} {R : ℝ} (hn : 1 ≤ n)
    (hs : IsMatching n s) (hp : s.card = p) (hR : 1 ≤ R) :
    normalizedScore n R s ≤
      (if p = 1 then R else 1) / ((2 * n - p).factorial : ℝ) := by
  have hd : (0 : ℝ) < ((2 * n - p).factorial : ℝ) := by positivity
  by_cases hp1 : p = 1
  · rw [hp1] at hp hd ⊢
    simp only [normalizedScore, hp, ite_true]
    exact div_le_div_of_nonneg_right (identity_power_le hn hs hR) (le_of_lt hd)
  · have hz := identities_zero_of_card_ne_one hn hs (by omega)
    simp [normalizedScore, hz, hp, hp1]

theorem profile_attained {n p : ℕ} {R : ℝ} (hn : 1 ≤ n) (hp : p ≤ n)
    (hR : 1 ≤ R) :
    ∃ s : Matching, IsMatching n s ∧ s.card = p ∧
      normalizedScore n R s =
        (if p = 1 then R else 1) / ((2 * n - p).factorial : ℝ) := by
  by_cases hp1 : p = 1
  · subst p
    refine ⟨{endpoint n}, endpoint_valid n hn, by simp, ?_⟩
    simp [normalizedScore, identities_classification hn (endpoint_valid n hn)]
  · refine ⟨diagonal p, diagonal_valid n p hp, diagonal_card p, ?_⟩
    have hz := identities_zero_of_card_ne_one hn (diagonal_valid n p hp)
      (by simpa [diagonal_card] using hp1)
    simp [normalizedScore, hz, diagonal_card, hp1]

theorem exact_length_profile {n k : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (hk₁ : n ≤ k) (hk₂ : k ≤ 2 * n) (hR : 1 ≤ R) :
    IsGreatest {v : ℝ | ∃ s : Matching, IsMatching n s ∧
      2 * n - s.card = k ∧ normalizedScore n R s = v}
      (lengthProfile n R k) := by
  have hp : 2 * n - k ≤ n := by omega
  have hkp : 2 * n - (2 * n - k) = k := by omega
  have hone : 2 * n - k = 1 ↔ k = 2 * n - 1 := by omega
  constructor
  · rcases profile_attained hn hp hR with ⟨s, hs, hcard, hscore⟩
    refine ⟨s, hs, by omega, ?_⟩
    simpa [lengthProfile, hkp, hone] using hscore
  · intro v hv
    rcases hv with ⟨s, hs, hlen, rfl⟩
    have hcard := matching_card_le hs
    have heq : s.card = 2 * n - k := by omega
    have h := profile_upper hn hs heq hR
    simpa [lengthProfile, hkp, hone] using h

end
end PIPLength
