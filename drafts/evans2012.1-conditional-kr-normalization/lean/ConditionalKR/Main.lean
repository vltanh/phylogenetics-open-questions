import ConditionalKR.Defs

namespace ConditionalKR

open scoped BigOperators

theorem selected_le_mass (t : PoolTree) (a : Choice t) : selected t a ≤ mass t := by
  induction t with
  | leaf c => exact Nat.le_of_lt_succ a.isLt
  | edge l t ih => exact ih a
  | fork t u iht ihu => exact Nat.add_le_add (iht a.1) (ihu a.2)

theorem choice_at_budget (t : PoolTree) (k : ℕ) (hk : k ≤ mass t) :
    ∃ a : Choice t, selected t a = k := by
  induction t generalizing k with
  | leaf c => exact ⟨⟨k, by simpa [mass] using Nat.lt_succ_of_le hk⟩, rfl⟩
  | edge l t ih => exact ih k hk
  | fork t u iht ihu =>
    have hl : min k (mass t) ≤ mass t := min_le_right _ _
    have hr : k - min k (mass t) ≤ mass u := by simp only [mass] at hk; omega
    obtain ⟨a, ha⟩ := iht _ hl
    obtain ⟨b, hb⟩ := ihu _ hr
    refine ⟨(a, b), ?_⟩
    simp only [selected, ha, hb]
    omega

theorem mem_feasible_iff (t : PoolTree) (k : ℕ) (a : Choice t) :
    a ∈ feasible t k ↔ selected t a = k := by
  classical
  simp [feasible]

theorem score_le_maximum (t : PoolTree) (k : ℕ) (a : Choice t)
    (ha : selected t a = k) : score t a ≤ maximum t k := by
  classical
  exact Finset.le_sup ((mem_feasible_iff t k a).2 ha)

theorem maximum_le (t : PoolTree) (k b : ℕ)
    (h : ∀ a : Choice t, selected t a = k → score t a ≤ b) : maximum t k ≤ b := by
  classical
  exact Finset.sup_le (fun a ha => h a ((mem_feasible_iff t k a).1 ha))

theorem maximum_attained (t : PoolTree) (k : ℕ) (hk : k ≤ mass t) :
    ∃ a : Choice t, selected t a = k ∧ score t a = maximum t k := by
  classical
  obtain ⟨a, ha⟩ := choice_at_budget t k hk
  have hne : (feasible t k).Nonempty := ⟨a, (mem_feasible_iff t k a).2 ha⟩
  obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup (feasible t k) hne (score t)
  exact ⟨b, (mem_feasible_iff t k b).1 hb, heq.symm⟩

theorem maximum_leaf (c k : ℕ) : maximum (.leaf c) k = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact maximum_le _ _ _ (fun a _ => by simp [score])

theorem maximum_impossible (t : PoolTree) (k : ℕ) (hk : mass t < k) :
    maximum t k = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply maximum_le
  intro a ha
  have := selected_le_mass t a
  omega

theorem maximum_edge (l : ℕ) (t : PoolTree) (k : ℕ) :
    maximum (.edge l t) k =
      if k ≤ mass t then maximum t k + l * Nat.dist (2 * k) (mass t) else 0 := by
  classical
  by_cases hk : k ≤ mass t
  · rw [if_pos hk]
    apply le_antisymm
    · apply maximum_le
      intro a ha
      have hab : selected t a = k := ha
      simp only [score, hab]
      exact Nat.add_le_add_right (score_le_maximum t k a hab) _
    · obtain ⟨a, ha, hm⟩ := maximum_attained t k hk
      have h := score_le_maximum (.edge l t) k a ha
      simpa [score, ha, hm] using h
  · rw [if_neg hk]
    exact maximum_impossible _ _ (by simpa [mass] using Nat.lt_of_not_ge hk)

theorem mem_splitBudgets (t u : PoolTree) (k i : ℕ) :
    i ∈ splitBudgets t u k ↔ i ≤ k ∧ i ≤ mass t ∧ k - i ≤ mass u := by
  classical
  simp [splitBudgets, Nat.lt_succ_iff, and_assoc]

theorem maximum_fork (t u : PoolTree) (k : ℕ) :
    maximum (.fork t u) k =
      (splitBudgets t u k).sup (fun i => maximum t i + maximum u (k - i)) := by
  classical
  apply le_antisymm
  · apply maximum_le
    intro a ha
    have hab : selected t a.1 + selected u a.2 = k := ha
    have hl := selected_le_mass t a.1
    have hr := selected_le_mass u a.2
    have hsub : k - selected t a.1 = selected u a.2 := by omega
    have hi : selected t a.1 ∈ splitBudgets t u k := by
      apply (mem_splitBudgets t u k _).2
      exact ⟨by omega, hl, by simpa [hsub] using hr⟩
    apply Finset.le_sup_of_le hi
    change score t a.1 + score u a.2 ≤ maximum t (selected t a.1) +
      maximum u (k - selected t a.1)
    rw [hsub]
    exact Nat.add_le_add (score_le_maximum t _ a.1 rfl) (score_le_maximum u _ a.2 rfl)
  · apply Finset.sup_le
    intro i hi
    obtain ⟨hik, hit, hiu⟩ := (mem_splitBudgets t u k i).1 hi
    obtain ⟨a, ha, hma⟩ := maximum_attained t i hit
    obtain ⟨b, hb, hmb⟩ := maximum_attained u (k - i) hiu
    have hsel : selected (.fork t u) (a, b) = k := by
      simp only [selected, ha, hb]
      omega
    have h := score_le_maximum (.fork t u) k (a, b) hsel
    simpa only [score, hma, hmb] using h

/-- Paper Theorem 2: the recurrence computes the genuine maximum over all allocations. -/
theorem dp_correct (t : PoolTree) (k : ℕ) : dp t k = maximum t k := by
  induction t generalizing k with
  | leaf c => simpa [dp] using (maximum_leaf c k).symm
  | edge l t ih => simpa only [dp, ih] using (maximum_edge l t k).symm
  | fork t u iht ihu => simpa only [dp, iht, ihu] using (maximum_fork t u k).symm

/-- Paper Theorem 1: no positive path-only scale obeys both stated axioms. -/
theorem no_reference_only_scale
    (s : ℝ → ℝ)
    (positive : ∀ a : ℝ, 0 < a → 0 < s a)
    (extension : ∀ a b : ℝ, 0 < a → a ≤ b → s a = s b)
    (homogeneous : ∀ a c : ℝ, 0 < a → 0 < c → s (c * a) = c * s a) : False := by
  have hp := positive 1 (by norm_num)
  have he := extension 1 2 (by norm_num) (by norm_num)
  have hh := homogeneous 1 2 (by norm_num) (by norm_num)
  norm_num at hh
  linarith

/-- Paper Theorem 3(a): every feasible allocation has relative separation in [0,1]. -/
theorem normalized_bounds (t : PoolTree) (n : ℕ) (a : Choice t)
    (ha : selected t a = n) : 0 ≤ normalized t n a ∧ normalized t n a ≤ 1 := by
  have h := score_le_maximum t n a ha
  have hq : (score t a : ℚ) ≤ (maximum t n : ℚ) := by exact_mod_cast h
  constructor
  · exact div_nonneg (by positivity) (by positivity)
  · by_cases hm : maximum t n = 0
    · simp [normalized, hm]
    · have hp : (0 : ℚ) < maximum t n := by exact_mod_cast Nat.pos_of_ne_zero hm
      exact (div_le_one hp).2 hq

/-- Paper Theorem 3(b): the nondegenerate normalizer is sharp. -/
theorem normalized_attained (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (hm : maximum t n ≠ 0) :
    ∃ a : Choice t, selected t a = n ∧ normalized t n a = 1 := by
  obtain ⟨a, ha, hmax⟩ := maximum_attained t n hn
  refine ⟨a, ha, ?_⟩
  have hq : (maximum t n : ℚ) ≠ 0 := by exact_mod_cast hm
  simp [normalized, hmax, hq]

/-- Paper Theorem 3(c): sharpness characterizes the common positive denominator. -/
theorem unique_sharp_denominator (t : PoolTree) (n : ℕ) (hn : n ≤ mass t)
    (d : ℚ) (hd : 0 < d)
    (upper : ∀ a : Choice t, selected t a = n → (score t a : ℚ) / d ≤ 1)
    (sharp : ∃ a : Choice t, selected t a = n ∧ (score t a : ℚ) / d = 1) :
    d = (maximum t n : ℚ) := by
  obtain ⟨a, ha, hmax⟩ := maximum_attained t n hn
  have hu : (maximum t n : ℚ) ≤ d := by
    have := (div_le_one hd).1 (upper a ha)
    simpa [hmax] using this
  obtain ⟨b, hb, hs⟩ := sharp
  have hs' : (score t b : ℚ) = d := (div_eq_one_iff_eq (ne_of_gt hd)).1 hs
  have hl : (score t b : ℚ) ≤ (maximum t n : ℚ) := by
    exact_mod_cast score_le_maximum t n b hb
  linarith

/-- Paper Lemma 4(a): subdivisions do not change the edge score. -/
theorem subdivision_score (l₁ l₂ : ℕ) (t : PoolTree) (a : Choice t) :
    score (.edge (l₁ + l₂) t) a = score (.edge l₁ (.edge l₂ t)) a := by
  simp only [score, mass, selected]
  ring

/-- Paper Lemma 4(b): zero pooled mass on a pendant edge has no effect. -/
theorem empty_branch_score (l : ℕ) (t : PoolTree) (a : Choice t) :
    score (.fork t (.edge l (.leaf 0))) (a, (0 : Fin 1)) = score t a := by
  simp [score, selected, mass, Nat.dist]

/-- Paper Lemma 4(c): complementing a split preserves its balanced discrepancy. -/
theorem reverse_split (n c x : ℕ) (hc : c ≤ 2 * n) (hx : x ≤ c)
    (hxn : x ≤ n) (hother : n - x ≤ 2 * n - c) :
    Nat.dist (2 * (n - x)) (2 * n - c) = Nat.dist (2 * x) c := by
  simp only [Nat.dist]
  omega

/-- Paper Lemma 4(d): a common change of branch-length units cancels. -/
theorem common_scale_ratio (a b q : ℚ) (hq : q ≠ 0) :
    (q * a) / (q * b) = a / b := by
  exact mul_div_mul_left a b hq

theorem maximum_of_equiv (t u : PoolTree) (e : Choice t ≃ Choice u)
    (hcount : ∀ a, selected u (e a) = selected t a)
    (hscore : ∀ a, score u (e a) = score t a) (k : ℕ) :
    maximum t k = maximum u k := by
  apply le_antisymm
  · apply maximum_le
    intro a ha
    rw [← hscore a]
    exact score_le_maximum u k (e a) ((hcount a).trans ha)
  · apply maximum_le
    intro b hb
    have hc : selected t (e.symm b) = k := by
      simpa using ((hcount (e.symm b)).symm.trans (by simpa using hb))
    have hs : score u b = score t (e.symm b) := by simpa using hscore (e.symm b)
    rw [hs]
    exact score_le_maximum t k (e.symm b) hc

/-- Paper Lemma 4(e): subdivision preserves the maximum and the normalized value. -/
theorem subdivision_invariant (l₁ l₂ : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.edge (l₁ + l₂) t) k = maximum (.edge l₁ (.edge l₂ t)) k ∧
    normalized (.edge (l₁ + l₂) t) k a = normalized (.edge l₁ (.edge l₂ t)) k a := by
  have hm : maximum (.edge (l₁ + l₂) t) k = maximum (.edge l₁ (.edge l₂ t)) k := by
    let e : Choice (.edge (l₁ + l₂) t) ≃ Choice (.edge l₁ (.edge l₂ t)) :=
      Equiv.refl (Choice t)
    apply maximum_of_equiv _ _ e
    · intro b; rfl
    · intro b; exact (subdivision_score l₁ l₂ t b).symm
  exact ⟨hm, by simp only [normalized, hm, subdivision_score]⟩

/-- Paper Lemma 4(f): arbitrary unused pendant length changes neither quantity. -/
theorem empty_extension_invariant (l : ℕ) (t : PoolTree) (k : ℕ) (a : Choice t) :
    maximum (.fork t (.edge l (.leaf 0))) k = maximum t k ∧
    normalized (.fork t (.edge l (.leaf 0))) k (a, (0 : Fin 1)) = normalized t k a := by
  let e : Choice t ≃ Choice (.fork t (.edge l (.leaf 0))) :=
    { toFun := fun b => (b, (0 : Fin 1))
      invFun := fun b => b.1
      left_inv := fun _ => rfl
      right_inv := fun b => Prod.ext rfl (Subsingleton.elim (0 : Fin 1) b.2) }
  have hm : maximum t k = maximum (.fork t (.edge l (.leaf 0))) k := by
    apply maximum_of_equiv _ _ e
    · intro b
      change selected t b + 0 = selected t b
      exact Nat.add_zero _
    · intro b; exact empty_branch_score l t b
  exact ⟨hm.symm, by simp only [normalized, ← hm, empty_branch_score]⟩

theorem star_term_bound (c x : ℕ) (hx : x ≤ c) : Nat.dist (2 * x) c ≤ c := by
  simp only [Nat.dist]
  omega

theorem star_term_saturation (c x : ℕ) (hx : x ≤ c) :
    Nat.dist (2 * x) c = c ↔ x = 0 ∨ x = c := by
  simp only [Nat.dist]
  omega

/-- Paper Theorem 5(a): the universal unit-star upper bound and its equality case. -/
theorem star_upper_and_equality {ι : Type*} [Fintype ι]
    (c a : ι → ℕ) (ha : ∀ i, a i ≤ c i) :
    starScore c a ≤ ∑ i, c i ∧
      (starScore c a = ∑ i, c i ↔ ∀ i, a i = 0 ∨ a i = c i) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι), Nat.dist (2 * a i) (c i) ≤ c i :=
    fun i _ => star_term_bound (c i) (a i) (ha i)
  constructor
  · exact Finset.sum_le_sum hterm
  · rw [starScore, Finset.sum_eq_sum_iff_of_le hterm]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' (fun i => star_term_saturation (c i) (a i) (ha i))

/-- Paper Theorem 5(b): the exact, unrestricted PARTITION correspondence. -/
theorem star_partition_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧ starScore c a = ∑ i, c i) ↔
      BalancedPartition c n := by
  classical
  constructor
  · rintro ⟨a, ⟨ha, hsum⟩, hsat⟩
    have hend := (star_upper_and_equality c a ha).2.1 hsat
    refine ⟨Finset.univ.filter (fun i => a i = c i), ?_⟩
    rw [Finset.sum_filter]
    calc
      (∑ i, if a i = c i then c i else 0) = ∑ i, a i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : a i = c i
        · simp [h]
        · have hz : a i = 0 := (hend i).resolve_right h
          rw [if_neg h, hz]
      _ = n := hsum
  · rintro ⟨s, hs⟩
    let a : ι → ℕ := fun i => if i ∈ s then c i else 0
    have ha : ∀ i, a i ≤ c i := by intro i; dsimp [a]; split_ifs <;> omega
    have hsum : ∑ i, a i = n := by simpa [a] using hs
    refine ⟨a, ⟨ha, hsum⟩, ?_⟩
    apply (star_upper_and_equality c a ha).2.2
    intro i
    dsimp [a]
    by_cases h : i ∈ s <;> simp [h]

/-- Paper Theorem 6(a): a uniform bound for any additional nonnegative edge cuts. -/
theorem cutResidual_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c a : ι → ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ)
    (ha : ∀ i, a i ≤ c i) : cutResidual c a cuts lengths ≤ cutBound c lengths := by
  unfold cutResidual cutBound
  calc
    (∑ e, lengths e * Nat.dist (2 * ∑ i ∈ cuts e, a i) (∑ i ∈ cuts e, c i))
        ≤ ∑ e, lengths e * ∑ i, c i := by
          apply Finset.sum_le_sum
          intro e _
          apply Nat.mul_le_mul_left
          have hlocal : (∑ i ∈ cuts e, a i) ≤ ∑ i ∈ cuts e, c i :=
            Finset.sum_le_sum (fun i _ => ha i)
          exact (star_term_bound _ _ hlocal).trans
            (Finset.sum_le_sum_of_subset (Finset.subset_univ (cuts e)))
    _ = (∑ e, lengths e) * ∑ i, c i := by rw [Finset.sum_mul]

theorem amplified_threshold (s total B r : ℕ) (hs : s ≤ total) (hr : r ≤ B) :
    (B + 1) * total ≤ (B + 1) * s + r ↔ s = total := by
  constructor
  · intro h
    by_contra hne
    have hstep : s + 1 ≤ total := by omega
    have hmul := Nat.mul_le_mul_left (B + 1) hstep
    nlinarith
  · intro h
    subst s
    omega

/-- Paper Theorem 6(b): hardness survives all additional finite nonnegative cuts.
    In particular these can be the positive internal edges of a binary caterpillar. -/
theorem amplified_partition_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : ι → ℕ) (n : ℕ) (cuts : κ → Finset ι) (lengths : κ → ℕ) :
    (∃ a : ι → ℕ, StarFeasible c n a ∧
      (cutBound c lengths + 1) * (∑ i, c i) ≤
        (cutBound c lengths + 1) * starScore c a + cutResidual c a cuts lengths) ↔
      BalancedPartition c n := by
  rw [← star_partition_iff c n]
  constructor
  · rintro ⟨a, ha, ht⟩
    refine ⟨a, ha, ?_⟩
    exact (amplified_threshold _ _ _ _ (star_upper_and_equality c a ha.1).1
      (cutResidual_le c a cuts lengths ha.1)).1 ht
  · rintro ⟨a, ha, heq⟩
    refine ⟨a, ha, ?_⟩
    exact (amplified_threshold _ _ _ _ (star_upper_and_equality c a ha.1).1
      (cutResidual_le c a cuts lengths ha.1)).2 heq

end ConditionalKR
