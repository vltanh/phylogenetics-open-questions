import CompactExtrema.Gap

namespace CompactExtrema

@[simp] theorem broom_size (k : ℕ) : (broom k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [broom, ih]

theorem broom_not_caterpillar (k : ℕ) : ¬ Caterpillar (broom k) := by
  induction k with
  | zero => simp [broom, Caterpillar]
  | succ k ih =>
      intro h
      rcases h with ⟨_, hb⟩ | ⟨he, _⟩
      · exact ih hb
      · have hs := congrArg Shape.size he
        simp at hs

theorem broom_cherry (k : ℕ) : Cherry (broom k) 1 := by
  induction k with
  | zero => exact Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩)
  | succ k ih => exact Or.inr (Or.inr ⟨1, ih, rfl⟩)

/-- On the extremizing noncaterpillar there is exactly one extra constraint. -/
theorem broom_constraints (k : ℕ) (x : ℕ → ℕ) (off : ℕ) :
    Constraints (broom k) x off ↔
      (∀ i, i ≤ (broom k).size → mass x off i ≤ i) ∧ x (off + 1) ≤ 1 := by
  constructor
  · intro h
    exact ⟨constraints_prefix _ _ _ h, constraints_cherry _ _ _ 1 h (broom_cherry k)⟩
  · induction k generalizing off with
    | zero =>
        rintro ⟨hp, h1⟩
        have hp1 := hp 1 (by decide)
        have hp3 := hp 3 (by decide)
        change (True ∧ True ∧ mass x off 1 ≤ 1) ∧
          (True ∧ True ∧ mass x (off + 1) 1 ≤ 1) ∧ mass x off 3 ≤ 3
        exact ⟨⟨True.intro, True.intro, hp1⟩,
          ⟨True.intro, True.intro, by simpa using h1⟩, hp3⟩
    | succ k ih =>
        rintro ⟨hp, h1⟩
        refine ⟨True.intro, ?_, hp _ (le_refl _)⟩
        simp only [Shape.size, Nat.add_zero] at *
        apply ih off
        exact ⟨fun i hi => hp i (by simp at *; omega), h1⟩

theorem mass_ge_coordinate (x : ℕ → ℕ) (off len i : ℕ) (hi : i < len) :
    x (off + i) ≤ mass x off len := by
  induction len with
  | zero => omega
  | succ len ih =>
      by_cases h : i < len
      · have := ih h
        simp only [mass]
        omega
      · have he : i = len := by omega
        subst i
        simp only [mass]
        omega

theorem mass_shift (x : ℕ → ℕ) (off len : ℕ) :
    mass (fun i => x (off + i)) 0 len = mass x off len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [mass, ih]

theorem tail_total (n : ℕ) (y : Labels n) (hn : 2 ≤ n)
    (h2 : mass (read y) 0 2 = 2) (ht : mass (read y) 0 n = n) :
    mass (read y) 2 (n - 2) = n - 2 := by
  have h := mass_add (read y) 0 2 (n - 2)
  have he : 2 + (n - 2) = n := by omega
  simp only [he, h2, ht, Nat.zero_add] at h
  omega

def tailLabels (n : ℕ) (y : Labels n) (hn : 2 ≤ n)
    (h2 : mass (read y) 0 2 = 2) (ht : mass (read y) 0 n = n) :
    Labels (n - 2) := fun i =>
  ⟨read y (2 + i.val), by
    have hb := mass_ge_coordinate (read y) 2 (n - 2) i.val i.isLt
    rw [tail_total n y hn h2 ht] at hb
    omega⟩

theorem read_tailLabels (n : ℕ) (y : Labels n) (hn : 2 ≤ n)
    (h2 : mass (read y) 0 2 = 2) (ht : mass (read y) 0 n = n) :
    read (tailLabels n y hn h2 ht) = fun i => read y (2 + i) := by
  funext i
  by_cases hi : i < n - 2
  · simp [read, hi, tailLabels]
  · have hi' : ¬ 2 + i < n := by omega
    simp [read, hi, hi']

/-- Deleting initial coordinates zero and two recovers a smaller Catalan vector. -/
theorem tail_catalan (n : ℕ) (y : Labels n) (hn : 2 ≤ n)
    (hy : y ∈ catalanLabels n) (h2 : mass (read y) 0 2 = 2)
    (ht : mass (read y) 0 n = n) :
    tailLabels n y hn h2 ht ∈ catalanLabels (n - 2) := by
  classical
  simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rw [read_tailLabels]
  constructor
  · rw [mass_shift]
    exact tail_total n y hn h2 hy.1
  · intro k hk
    rw [mass_shift]
    have hp := hy.2 (2 + k) (by omega)
    rw [mass_add (read y) 0 2 k] at hp
    simp only [h2, Nat.zero_add] at hp
    omega

/-- The complement for the balanced-core family is precisely the insertion image. -/
theorem broom_complement_image (k : ℕ) :
    let n := (broom k).size
    let hn : 2 ≤ n := by simp [n]
    let hj : 1 < n := by simp [n]
    catalanLabels n \ compactLabels (broom k) =
      (catalanLabels (n - 2)).image (gapLabels n 1 hn hj) := by
  classical
  dsimp only
  let n := (broom k).size
  have hn : 2 ≤ n := by simp [n]
  have hj : 1 < n := by simp [n]
  have hj2 : 1 + 1 < n := by simp [n]
  apply Finset.Subset.antisymm
  · intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hycat, hynot⟩
    have hyprops : mass (read y) 0 n = n ∧ PrefixBound (read y) n := by
      simpa only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and] using hycat
    have h1 : ¬ read y 1 ≤ 1 := by
      intro h1
      apply hynot
      simp only [compactLabels, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hyprops.1, (broom_constraints k (read y) 0).mpr ⟨hyprops.2, by simpa using h1⟩⟩
    have hprefix := hyprops.2 2 hn
    simp only [mass, Nat.zero_add, zero_add] at hprefix
    have hy0 : read y 0 = 0 := by omega
    have hy1 : read y 1 = 2 := by omega
    have h2 : mass (read y) 0 2 = 2 := by simp [mass, hy0, hy1]
    let x := tailLabels n y hn h2 hyprops.1
    have hx : x ∈ catalanLabels (n - 2) := tail_catalan n y hn hycat h2 hyprops.1
    refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
    funext i
    apply Fin.ext
    have hread : read (gapLabels n 1 hn hj x) i.val = read y i.val := by
      rw [read_gapLabels]
      by_cases hi0 : i.val = 0
      · simp [inflate, hi0, hy0]
      · by_cases hi1 : i.val = 1
        · simp [inflate, hi0, hi1, hy1]
        · have hi : ¬ i.val < 1 := by omega
          have he : 2 + (i.val - 2) = i.val := by omega
          simp only [inflate, if_neg hi0, if_neg hi1, if_neg hi]
          rw [show read x = fun i => read y (2 + i) from read_tailLabels n y hn h2 hyprops.1]
          simp only [he]
    calc
      (gapLabels n 1 hn hj x i).val = read (gapLabels n 1 hn hj x) i.val := by
        unfold read
        rw [dif_pos (show i.val < n from i.isLt)]
      _ = read y i.val := hread
      _ = (y i).val := by
        unfold read
        rw [dif_pos i.isLt]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr (gapLabels_forbidden (broom k) 1 (by decide) hj2
      (broom_cherry k) x hx)

/-- Theorem 4: the quantitative gap is attained at every possible size. -/
theorem broom_attains_gap (k : ℕ) :
    compactCount (broom k) + catalanCount (k + 1) = catalanCount (k + 3) := by
  classical
  have he := broom_complement_image k
  dsimp only at he
  have hcard := congrArg Finset.card he
  rw [Finset.card_sdiff_of_subset (compact_subset_catalan (broom k)),
    Finset.card_image_of_injective _ (gapLabels_injective _ _ _ _ (by decide))] at hcard
  change catalanCount (broom k).size - compactCount (broom k) =
    catalanCount ((broom k).size - 2) at hcard
  have hle := compact_count_le (broom k)
  simp only [broom_size] at hcard hle
  have he : k + 3 - 2 = k + 1 := by omega
  rw [he] at hcard
  omega

/-- Theorem 4, extremal formulation: the greatest noncaterpillar count. -/
theorem maximum_noncaterpillar_count (k : ℕ) :
    IsGreatest {m : ℕ | ∃ t : Shape, t.size = k + 3 ∧
      ¬ Caterpillar t ∧ compactCount t = m}
      (catalanCount (k + 3) - catalanCount (k + 1)) := by
  constructor
  · refine ⟨broom k, broom_size k, broom_not_caterpillar k, ?_⟩
    have h := broom_attains_gap k
    omega
  · intro m hm
    obtain ⟨t, hs, hc, rfl⟩ := hm
    have h := noncaterpillar_gap t hc
    rw [hs] at h
    have he : k + 3 - 2 = k + 1 := by omega
    rw [he] at h
    omega

end CompactExtrema
