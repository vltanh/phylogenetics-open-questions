import CompactExtrema.Defs

namespace CompactExtrema

@[simp] theorem mass_zero (x : ℕ → ℕ) (off : ℕ) : mass x off 0 = 0 := rfl
@[simp] theorem mass_one (x : ℕ → ℕ) (off : ℕ) : mass x off 1 = x off := by
  simp [mass]

theorem mass_add (x : ℕ → ℕ) (off a b : ℕ) :
    mass x off (a + b) = mass x off a + mass x (off + a) b := by
  induction b with
  | zero => simp [mass]
  | succ b ih => simp [mass, ih, Nat.add_assoc]

theorem mass_add_functions (x y : ℕ → ℕ) (off len : ℕ) :
    mass (fun i => x i + y i) off len = mass x off len + mass y off len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [mass, ih]; omega

theorem mass_pulse (j w off len : ℕ) :
    mass (pulse j w) off len = if off ≤ j ∧ j < off + len then w else 0 := by
  induction len with
  | zero => simp [mass]
  | succ len ih =>
      simp only [mass, ih, pulse]
      by_cases h : off ≤ j ∧ j < off + len
      · have hne : off + len ≠ j := by omega
        have h' : off ≤ j ∧ j < off + (len + 1) := by omega
        simp [h, hne, h']
      · by_cases he : off + len = j
        · have h' : off ≤ j ∧ j < off + (len + 1) := by omega
          simp [h, he, h']
        · have h' : ¬ (off ≤ j ∧ j < off + (len + 1)) := by omega
          simp [h, he, h']

@[simp] theorem size_eq_zero (t : Shape) : t.size = 0 ↔ t = .leaf := by
  cases t <;> simp

/-- Lemma 1: subtree capacities imply every postorder prefix capacity. -/
theorem constraints_prefix (t : Shape) (x : ℕ → ℕ) (off : ℕ)
    (h : Constraints t x off) :
    ∀ k, k ≤ t.size → mass x off k ≤ k := by
  induction t generalizing off with
  | leaf =>
      intro k hk
      have hkzero : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      simp
  | node a b ia ib =>
      rcases h with ⟨ha, hb, hab⟩
      intro k hk
      by_cases hkA : k ≤ a.size
      · exact ia off ha k hkA
      · by_cases hkAB : k ≤ a.size + b.size
        · have hB : k - a.size ≤ b.size := by omega
          have heq : a.size + (k - a.size) = k := by omega
          have hleft := ia off ha a.size (le_refl _)
          have hright := ib (off + a.size) hb (k - a.size) hB
          have hsplit := mass_add x off a.size (k - a.size)
          rw [heq] at hsplit
          omega
        · have heq : k = a.size + b.size + 1 := by simp only [Shape.size] at hk; omega
          simpa [heq] using hab

/-- Lemma 2: on a caterpillar all subtree constraints are prefix constraints. -/
theorem caterpillar_constraints (t : Shape) :
    ∀ (ht : Caterpillar t) (x : ℕ → ℕ) (off : ℕ),
      (∀ k, k ≤ t.size → mass x off k ≤ k) → Constraints t x off := by
  induction t with
  | leaf => intros; trivial
  | node a b ia ib =>
      intro ht x off h
      rcases ht with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · refine ⟨True.intro, ?_, h _ (le_refl _)⟩
        simp only [Shape.size, Nat.add_zero] at *
        exact ib hb x off (fun k hk => h k (by omega))
      · refine ⟨ia ha x off (fun k hk => h k (by simp; omega)), True.intro,
          h _ (le_refl _)⟩

theorem cherry_zero (t : Shape) : 0 < t.size → Cherry t 0 := by
  induction t with
  | leaf => intro h; simp at h
  | node a b ia ib =>
      intro h
      by_cases ha : a = .leaf
      · subst a
        by_cases hb : b = .leaf
        · subst b; exact Or.inl ⟨rfl, rfl, rfl⟩
        · have hbpos : 0 < b.size := by
            have hn : b.size ≠ 0 := fun he => hb ((size_eq_zero b).mp he)
            omega
          exact Or.inr (Or.inr ⟨0, ib hbpos, by simp⟩)
      · have hapos : 0 < a.size := by
          have hn : a.size ≠ 0 := fun he => ha ((size_eq_zero a).mp he)
          omega
        exact Or.inr (Or.inl (ia hapos))

/-- Lemma 3: every noncaterpillar has a cherry after the first event. -/
theorem second_cherry (t : Shape) :
    ¬ Caterpillar t → ∃ j, 0 < j ∧ j + 1 < t.size ∧ Cherry t j := by
  induction t with
  | leaf => intro h; exact False.elim (h True.intro)
  | node a b ia ib =>
      intro h
      by_cases ha : a = .leaf
      · subst a
        have hb : ¬ Caterpillar b := fun hb => h (Or.inl ⟨rfl, hb⟩)
        obtain ⟨j, hj, hn, hc⟩ := ib hb
        exact ⟨j, hj, by simp; omega, Or.inr (Or.inr ⟨j, hc, by simp⟩)⟩
      · by_cases hb : b = .leaf
        · subst b
          have ha' : ¬ Caterpillar a := fun ha' => h (Or.inr ⟨rfl, ha'⟩)
          obtain ⟨j, hj, hn, hc⟩ := ia ha'
          exact ⟨j, hj, by simp; omega, Or.inr (Or.inl hc)⟩
        · have ha' : 0 < a.size := by
            have hn : a.size ≠ 0 := fun he => ha ((size_eq_zero a).mp he)
            omega
          have hb' : 0 < b.size := by
            have hn : b.size ≠ 0 := fun he => hb ((size_eq_zero b).mp he)
            omega
          exact ⟨a.size, ha', by simp; omega,
            Or.inr (Or.inr ⟨0, cherry_zero b hb', by simp⟩)⟩

theorem constraints_cherry (t : Shape) (x : ℕ → ℕ) (off j : ℕ)
    (ht : Constraints t x off) (hc : Cherry t j) : x (off + j) ≤ 1 := by
  induction t generalizing off j with
  | leaf => exact False.elim hc
  | node a b ia ib =>
      rcases ht with ⟨ha, hb, hab⟩
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc | ⟨k, hc, rfl⟩
      · simpa [Shape.size, mass] using hab
      · exact ia off j ha hc
      · simpa [Nat.add_assoc] using ib (off + a.size) k hb hc

/-- Lemma 4: the two-point labeling is a Catalan composition. -/
theorem missing_prefix (n j : ℕ) (hj : j + 1 < n) :
    mass (missing n j) 0 n = n ∧ PrefixBound (missing n j) n := by
  have formula (k : ℕ) : mass (missing n j) 0 k =
      (if j < k then j + 1 else 0) +
      (if n - 1 < k then n - (j + 1) else 0) := by
    unfold missing
    rw [mass_add_functions, mass_pulse, mass_pulse]
    simp
  constructor
  · rw [formula]; split_ifs <;> omega
  · intro k hk
    rw [formula]
    split_ifs <;> omega

theorem missing_le (n j i : ℕ) (hj : j + 1 < n) : missing n j i ≤ n := by
  simp only [missing, pulse]
  split_ifs <;> omega

def missingLabels (n j : ℕ) (hj : j + 1 < n) : Labels n :=
  fun i => ⟨missing n j i.val, by have := missing_le n j i.val hj; omega⟩

theorem read_missingLabels (n j : ℕ) (hj : j + 1 < n) :
    read (missingLabels n j hj) = missing n j := by
  funext i
  by_cases hi : i < n
  · simp [read, hi, missingLabels]
  · have hij : i ≠ j := by omega
    have hin : i ≠ n - 1 := by omega
    simp [read, hi, missing, pulse, hij, hin]

/-- The injection is the identity on postorder coordinate vectors. -/
theorem compact_subset_catalan (t : Shape) :
    compactLabels t ⊆ catalanLabels t.size := by
  classical
  intro x hx
  simp only [compactLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx.1, constraints_prefix t (read x) 0 hx.2⟩

theorem caterpillar_labels_eq (t : Shape) (ht : Caterpillar t) :
    compactLabels t = catalanLabels t.size := by
  classical
  apply Finset.Subset.antisymm (compact_subset_catalan t)
  intro x hx
  simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [compactLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx.1, caterpillar_constraints t ht (read x) 0 hx.2⟩

theorem missing_not_compact (t : Shape) (j : ℕ) (hj : 0 < j)
    (hn : j + 1 < t.size) (hc : Cherry t j) :
    missingLabels t.size j hn ∈ catalanLabels t.size ∧
      missingLabels t.size j hn ∉ compactLabels t := by
  classical
  constructor
  · simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [read_missingLabels]
    exact missing_prefix t.size j hn
  · intro hx
    simp only [compactLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hch := constraints_cherry t (read (missingLabels t.size j hn)) 0 j hx.2 hc
    rw [read_missingLabels] at hch
    have hne : j ≠ t.size - 1 := by omega
    simp [missing, pulse, hne] at hch
    omega

/-- Theorem 1: the sharp universal bound and complete equality classification. -/
theorem compact_count_le (t : Shape) : compactCount t ≤ catalanCount t.size := by
  exact Finset.card_le_card (compact_subset_catalan t)

theorem noncaterpillar_strict (t : Shape) (ht : ¬ Caterpillar t) :
    compactCount t < catalanCount t.size := by
  classical
  obtain ⟨j, hj, hn, hc⟩ := second_cherry t ht
  obtain ⟨hcat, hnot⟩ := missing_not_compact t j hj hn hc
  have hne : compactLabels t ≠ catalanLabels t.size := by
    intro he
    rw [he] at hnot
    exact hnot hcat
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨compact_subset_catalan t, hne⟩)

theorem compact_count_eq_iff (t : Shape) :
    compactCount t = catalanCount t.size ↔ Caterpillar t := by
  constructor
  · intro he
    by_contra hn
    have := noncaterpillar_strict t hn
    omega
  · intro ht
    unfold compactCount catalanCount
    rw [caterpillar_labels_eq t ht]

@[simp] theorem spine_size (n : ℕ) : (spine n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine, ih]

theorem spine_caterpillar (n : ℕ) : Caterpillar (spine n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Or.inl ⟨rfl, ih⟩

/-- Theorem 2: the maximum is attained at every size, with no bounded-size restriction. -/
theorem maximum_compact_count (n : ℕ) :
    IsGreatest {k : ℕ | ∃ t : Shape, t.size = n ∧ compactCount t = k}
      (catalanCount n) := by
  constructor
  · refine ⟨spine n, spine_size n, ?_⟩
    simpa using (compact_count_eq_iff (spine n)).mpr (spine_caterpillar n)
  · intro k hk
    obtain ⟨t, hn, rfl⟩ := hk
    simpa [hn] using compact_count_le t

end CompactExtrema
