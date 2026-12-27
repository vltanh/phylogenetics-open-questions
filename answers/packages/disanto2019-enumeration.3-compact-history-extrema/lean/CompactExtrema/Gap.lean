import CompactExtrema.Main

namespace CompactExtrema

theorem read_le {n : ℕ} (x : Labels n) (i : ℕ) : read x i ≤ n := by
  unfold read
  split_ifs with hi
  · exact Nat.le_of_lt_succ (x ⟨i, hi⟩).isLt
  · omega

/-- Prefix sums after inserting a zero before all coordinates and a two at j. -/
theorem mass_inflate (x : ℕ → ℕ) (j : ℕ) (hj : 0 < j) (k : ℕ) :
    mass (inflate j x) 0 k =
      if k ≤ j then mass x 0 (k - 1) else mass x 0 (k - 2) + 2 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
      rw [mass, ih]
      by_cases hkj : k < j
      · have hkle : k ≤ j := by omega
        have hsle : k + 1 ≤ j := by omega
        by_cases hk : k = 0
        · subst k; simp [inflate, mass, Nat.ne_of_gt hj]
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
          have hkne : k ≠ j := by omega
          have heq : k - 1 + 1 = k := by omega
          simp only [if_pos hkle, if_pos hsle, Nat.add_sub_cancel,
            Nat.zero_add, inflate, if_neg hk, if_neg hkne, if_pos hkj]
          have hstep : mass x 0 (k - 1 + 1) = mass x 0 (k - 1) + x (k - 1) := by
            simp [mass]
          rw [heq] at hstep
          exact hstep.symm
      · by_cases he : k = j
        · subst k
          have hle : j ≤ j := le_refl _
          have hnle : ¬ j + 1 ≤ j := by omega
          have heq : j + 1 - 2 = j - 1 := by omega
          simp [inflate, hj.ne', hle, hnle, heq]
        · have hgt : j < k := by omega
          have hnle : ¬ k ≤ j := by omega
          have hs : ¬ k + 1 ≤ j := by omega
          have hk0 : k ≠ 0 := by omega
          have heq : k + 1 - 2 = (k - 2) + 1 := by omega
          simp only [if_neg hnle, if_neg hs, Nat.zero_add, inflate,
            if_neg hk0, if_neg he, if_neg hkj, heq, mass]
          omega

/-- Recover each source coordinate, proving that the insertion map is injective. -/
theorem inflate_recover (x : ℕ → ℕ) (j : ℕ) (hj : 0 < j) (i : ℕ) :
    inflate j x (if i + 1 < j then i + 1 else i + 2) = x i := by
  by_cases hi : i + 1 < j
  · have h0 : i + 1 ≠ 0 := by omega
    have hj' : i + 1 ≠ j := by omega
    simp [hi, inflate, h0, hj']
  · have h0 : i + 2 ≠ 0 := by omega
    have hj' : i + 2 ≠ j := by omega
    have hi' : ¬ i + 2 < j := by omega
    simp [hi, inflate, h0, hj', hi']

def gapLabels (n j : ℕ) (hn : 2 ≤ n) (hj : j < n)
    (x : Labels (n - 2)) : Labels n := fun i =>
  ⟨inflate j (read x) i.val, by
    have h1 := read_le x (i.val - 1)
    have h2 := read_le x (i.val - 2)
    unfold inflate
    split_ifs <;> omega⟩

theorem read_gapLabels (n j : ℕ) (hn : 2 ≤ n) (hj : j < n)
    (x : Labels (n - 2)) : read (gapLabels n j hn hj x) = inflate j (read x) := by
  funext i
  by_cases hi : i < n
  · simp [read, hi, gapLabels]
  · have hi0 : i ≠ 0 := by omega
    have hij : i ≠ j := by omega
    have hij' : ¬ i < j := by omega
    have hi' : ¬ i - 2 < n - 2 := by omega
    simp [read, hi, inflate, hi0, hij, hij', hi']

theorem gapLabels_injective (n j : ℕ) (hn : 2 ≤ n) (hj : j < n) (hj0 : 0 < j) :
    Function.Injective (gapLabels n j hn hj) := by
  intro x y hxy
  funext i
  apply Fin.ext
  have hread := congrArg (fun z => read z (if i.val + 1 < j then i.val + 1 else i.val + 2)) hxy
  rw [read_gapLabels, read_gapLabels, inflate_recover _ _ hj0,
    inflate_recover _ _ hj0] at hread
  simpa [read, i.isLt] using hread

/-- Lemma 5: each smaller Catalan composition supplies a distinct forbidden labeling. -/
theorem gapLabels_forbidden (t : Shape) (j : ℕ) (hj0 : 0 < j)
    (hj : j + 1 < t.size) (hc : Cherry t j)
    (x : Labels (t.size - 2)) (hx : x ∈ catalanLabels (t.size - 2)) :
    let hn : 2 ≤ t.size := by omega
    let hj' : j < t.size := by omega
    gapLabels t.size j hn hj' x ∈ catalanLabels t.size ∧
      gapLabels t.size j hn hj' x ∉ compactLabels t := by
  classical
  dsimp only
  have hn : 2 ≤ t.size := by omega
  have hj' : j < t.size := by omega
  simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  constructor
  · simp only [catalanLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [read_gapLabels]
    constructor
    · rw [mass_inflate _ _ hj0]
      have hnj : ¬ t.size ≤ j := by omega
      simp only [if_neg hnj, hx.1]
      omega
    · intro k hk
      rw [mass_inflate _ _ hj0]
      by_cases hkj : k ≤ j
      · rw [if_pos hkj]
        have hb : k - 1 ≤ t.size - 2 := by omega
        have hmass := hx.2 (k - 1) hb
        omega
      · rw [if_neg hkj]
        have hb : k - 2 ≤ t.size - 2 := by omega
        have hmass := hx.2 (k - 2) hb
        omega
  · intro hcompact
    simp only [compactLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hcompact
    have hch := constraints_cherry t _ 0 j hcompact.2 hc
    rw [read_gapLabels] at hch
    simp [inflate, hj0.ne'] at hch

/-- Theorem 3: a uniform Catalan gap for every noncaterpillar, at every size. -/
theorem noncaterpillar_gap (t : Shape) (ht : ¬ Caterpillar t) :
    compactCount t + catalanCount (t.size - 2) ≤ catalanCount t.size := by
  classical
  obtain ⟨j, hj0, hj, hc⟩ := second_cherry t ht
  have hn : 2 ≤ t.size := by omega
  have hj' : j < t.size := by omega
  let f := gapLabels t.size j hn hj'
  have hf : Function.Injective f := gapLabels_injective t.size j hn hj' hj0
  have himage : (catalanLabels (t.size - 2)).image f ⊆
      catalanLabels t.size \ compactLabels t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_sdiff.mpr (gapLabels_forbidden t j hj0 hj hc x hx)
  have hcard := Finset.card_le_card himage
  rw [Finset.card_image_of_injective _ hf,
    Finset.card_sdiff_of_subset (compact_subset_catalan t)] at hcard
  change catalanCount (t.size - 2) ≤ catalanCount t.size - compactCount t at hcard
  have hle := compact_count_le t
  omega

end CompactExtrema
