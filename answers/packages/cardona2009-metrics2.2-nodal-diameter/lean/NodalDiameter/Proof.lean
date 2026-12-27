module

public import NodalDiameter.Model

@[expose] public section

namespace NodalDiameter

private theorem count_leaves {α : Type} (T : Tree α) : T.labels.length = T.leafCount := by
  induction T with
  | leaf => rfl
  | fork _ _ hA hB => simp [Tree.labels, Tree.leafCount, hA, hB]

private theorem leaf_count_pos {α : Type} (T : Tree α) : 0 < T.leafCount := by
  induction T with
  | leaf => simp [Tree.leafCount]
  | fork _ _ hA hB => simp only [Tree.leafCount]; omega

private theorem valid_size {n : ℕ} (T : Tree (Fin n)) (hT : T.Valid) : T.leafCount = n := by
  classical
  have huniv : T.labels.toFinset = Finset.univ := by
    ext i
    simp [hT.2 i]
  rw [← count_leaves T, ← List.toFinset_card_of_nodup hT.1, huniv]
  simp

private def large {α : Type} (k : ℕ) (T : Tree α) : ℕ :=
  (T.subtreeSizes.filter fun s => decide (k ≤ s)).length

private theorem large_bound {α : Type} (T : Tree α) {k : ℕ} (hk : 2 ≤ k) :
    large k T ≤ T.leafCount + 1 - k := by
  induction T with
  | leaf x =>
    have h : ¬ k ≤ 1 := by omega
    simp [large, Tree.subtreeSizes, h]
  | fork A B ihA ihB =>
    have hA := leaf_count_pos A
    have hB := leaf_count_pos B
    simp only [large, Tree.subtreeSizes, Tree.leafCount, List.filter_cons, List.filter_append]
    change large k A ≤ _ at ihA
    change large k B ≤ _ at ihB
    by_cases h : k ≤ A.leafCount + B.leafCount
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_append]
      change large k A + large k B + 1 ≤ A.leafCount + B.leafCount + 1 - k
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_append]
      change large k A + large k B ≤ A.leafCount + B.leafCount + 1 - k
      omega

private def qualified (n k s : ℕ) : Bool := decide (k ≤ min s (n - s))

private def qualified_count {α : Type} (n k : ℕ) (T : Tree α) : ℕ :=
  (T.subtreeSizes.filter (qualified n k)).length

private theorem qualified_le_large (n k : ℕ) (sizes : List ℕ) :
    (sizes.filter (qualified n k)).length ≤ (sizes.filter (fun s => decide (k ≤ s))).length := by
  induction sizes with
  | nil => simp
  | cons s sizes ih =>
    by_cases h : k ≤ s <;> by_cases h' : k ≤ n - s <;>
      simp [qualified, le_min_iff, h, h', ih]; omega

private theorem qualified_small {α : Type} (T : Tree α) {n k : ℕ}
    (hk : 2 ≤ k) (hT : T.leafCount < k) : qualified_count n k T = 0 := by
  have h := (qualified_le_large n k T.subtreeSizes).trans (large_bound T hk)
  change qualified_count n k T ≤ _ at h
  omega

private theorem qualified_proper {α : Type} (T : Tree α) {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n / 2) (hT : T.leafCount < n) :
    qualified_count n k T ≤ n - 2 * k + 1 := by
  induction T with
  | leaf x => simp [qualified_count, Tree.subtreeSizes, qualified, le_min_iff, show ¬ k ≤ 1 by omega]
  | fork A B ihA ihB =>
    have posA := leaf_count_pos A
    have posB := leaf_count_pos B
    simp only [Tree.leafCount] at hT
    have boundA := (qualified_le_large n k A.subtreeSizes).trans (large_bound A hk)
    have boundB := (qualified_le_large n k B.subtreeSizes).trans (large_bound B hk)
    change qualified_count n k A ≤ _ at boundA
    change qualified_count n k B ≤ _ at boundB
    by_cases hfit : A.leafCount + B.leafCount ≤ n - k
    · have h := (qualified_le_large n k (Tree.fork A B).subtreeSizes).trans
          (large_bound (.fork A B) hk)
      change qualified_count n k (.fork A B) ≤ _ at h
      simp only [Tree.leafCount] at h
      omega
    · have hlarge : ¬ k ≤ n - (A.leafCount + B.leafCount) := by omega
      simp only [qualified_count, Tree.subtreeSizes, List.filter_cons, List.filter_append,
        qualified, le_min_iff, hlarge, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_append]
      change qualified_count n k A + qualified_count n k B ≤ _
      by_cases ha : k ≤ A.leafCount
      · by_cases hb : k ≤ B.leafCount
        · omega
        · rw [qualified_small B hk (by omega), add_zero]
          exact ihA (by omega)
      · rw [qualified_small A hk (by omega), zero_add]
        exact ihB (by omega)

theorem threshold_bound {n k : ℕ} (T : Tree (Fin n))
    (hT : T.Valid) (hk : 2 ≤ k) (hkn : k ≤ n / 2) :
    (T.suppressedSizes.filter (fun s => decide (k ≤ min s (n - s)))).length
      ≤ n - 2 * k + 1 := by
  have sz := valid_size T hT
  cases T with
  | leaf x => simp [Tree.suppressedSizes]
  | fork A B =>
    simp only [Tree.leafCount] at sz
    have posA := leaf_count_pos A
    have posB := leaf_count_pos B
    have headB : B.subtreeSizes = B.leafCount :: B.subtreeSizes.drop 1 := by
      cases B <;> rfl
    simp only [Tree.suppressedSizes, List.filter_append, List.length_append]
    change qualified_count n k A + (B.subtreeSizes.drop 1 |>.filter (qualified n k)).length ≤ _
    have dropB : (B.subtreeSizes.drop 1 |>.filter (qualified n k)).length ≤
        qualified_count n k B :=
      ((List.drop_sublist _ _).filter (qualified n k)).length_le
    by_cases ha : k ≤ A.leafCount
    · by_cases hb : k ≤ B.leafCount
      · have boundA := (qualified_le_large n k A.subtreeSizes).trans (large_bound A hk)
        have boundB := (qualified_le_large n k B.subtreeSizes).trans (large_bound B hk)
        change qualified_count n k A ≤ _ at boundA
        change qualified_count n k B ≤ _ at boundB
        have hq : qualified n k B.leafCount = true := by
          simp [qualified, le_min_iff, hb, show k ≤ n - B.leafCount by omega]
        have hcount : qualified_count n k B =
            (B.subtreeSizes.drop 1 |>.filter (qualified n k)).length + 1 := by
          unfold qualified_count
          conv_lhs => rw [headB]
          simp [hq]
        omega
      · have hzero := qualified_small B (n := n) hk (by omega : B.leafCount < k)
        have hbound := qualified_proper A hk hkn (by omega)
        omega
    · have hzero := qualified_small A (n := n) hk (by omega : A.leafCount < k)
      have hbound := qualified_proper B hk hkn (by omega)
      omega

private theorem directed_pos {α : Type} [DecidableEq α] (T : Tree α) {i j : α}
    (hi : i ∈ T.labels) (hj : j ∈ T.labels) (hne : i ≠ j) : 0 < T.split i j := by
  induction T with
  | leaf a =>
    simp only [Tree.labels, List.mem_singleton] at hi hj
    exact (hne (hi.trans hj.symm)).elim
  | fork A B ihA ihB =>
    simp only [Tree.labels, List.mem_append] at hi hj
    simp only [Tree.split]
    split
    · rename_i hA
      split
      · exact ihA hA ‹j ∈ A.labels›
      · omega
    · rename_i hA
      split
      · omega
      · exact ihB (hi.resolve_left hA) (hj.resolve_left ‹j ∉ A.labels›)

private theorem ordered_card (n : ℕ) : (orderedPairs n).card = n * (n - 1) := by
  have h : orderedPairs n = (Finset.univ : Finset (Fin n)).offDiag := by
    ext x
    simp [orderedPairs, Finset.mem_offDiag]
  rw [h, Finset.offDiag_card]
  simp [Nat.mul_sub_left_distrib]

theorem nodal_overlap_identity {n : ℕ} (T U : Tree (Fin n))
    (hT : T.Valid) (hU : U.Valid) :
    nodal T U + 2 * n * (n - 1) + 2 * overlap T U = splitSum T + splitSum U := by
  classical
  have scalar (ij : Fin n × Fin n) (hij : ij ∈ orderedPairs n) :
      (T.split ij.1 ij.2 - U.split ij.1 ij.2) +
        (U.split ij.1 ij.2 - T.split ij.1 ij.2) + 2 +
        2 * min (T.split ij.1 ij.2 - 1) (U.split ij.1 ij.2 - 1) =
        T.split ij.1 ij.2 + U.split ij.1 ij.2 := by
    have hne : ij.1 ≠ ij.2 := by simpa [orderedPairs] using hij
    have ht := directed_pos T (hT.2 ij.1) (hT.2 ij.2) hne
    have hu := directed_pos U (hU.2 ij.1) (hU.2 ij.2) hne
    omega
  have sum_eq := Finset.sum_congr rfl scalar
  have constant : (∑ _ ∈ orderedPairs n, (2 : ℕ)) = 2 * n * (n - 1) := by
    rw [Finset.sum_const, ordered_card, Nat.nsmul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, constant] at sum_eq
  simpa only [nodal, overlap, splitSum, Finset.sum_add_distrib] using sum_eq

private def clades {α : Type} : Tree α → List (List α)
  | .leaf x => [[x]]
  | .fork A B => (A.labels ++ B.labels) :: (clades A ++ clades B)

private theorem clade_sizes {α : Type} (T : Tree α) :
    (clades T).map List.length = T.subtreeSizes := by
  induction T with
  | leaf => rfl
  | fork A B ihA ihB =>
    simp [clades, Tree.subtreeSizes, ihA, ihB, count_leaves]

private theorem clade_nodup {α : Type} (T : Tree α) (hT : T.labels.Nodup) :
    ∀ l ∈ clades T, l.Nodup := by
  induction T with
  | leaf x => simp [clades]
  | fork A B ihA ihB =>
    simp only [Tree.labels] at hT
    intro l hl
    simp only [clades, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hl | hl
    · exact hT
    · exact ihA hT.of_append_left l hl
    · exact ihB hT.of_append_right l hl

private abbrev separates {α : Type} [DecidableEq α] (i j : α) (l : List α) : Prop :=
  i ∈ l ∧ j ∉ l

private theorem no_clade_contains {α : Type} [DecidableEq α]
    (T : Tree α) (i j : α) (hi : i ∉ T.labels) :
    ((clades T).map (fun l => if separates i j l then 1 else 0)).sum = 0 := by
  induction T with
  | leaf x => simp_all [clades, separates, Tree.labels]
  | fork A B ihA ihB =>
    simp only [Tree.labels, List.mem_append, not_or] at hi
    simp [clades, separates, hi.1, hi.2, ihA hi.1, ihB hi.2]

private theorem split_clades {α : Type} [DecidableEq α]
    (T : Tree α) (i j : α) (hi : i ∈ T.labels) (hT : T.labels.Nodup) :
    (if j ∈ T.labels then T.split i j else T.rootDist i + 1) =
      ((clades T).map (fun l => if separates i j l then 1 else 0)).sum := by
  induction T with
  | leaf x =>
    simp [clades, separates, Tree.labels, Tree.split, Tree.rootDist] at hi ⊢
    simp [hi]
  | fork A B ihA ihB =>
    simp only [Tree.labels, List.mem_append] at hi hT ⊢
    rw [List.nodup_append] at hT
    by_cases hia : i ∈ A.labels
    · have hib : i ∉ B.labels := fun h => hT.2.2 i hia i h rfl
      have zeroB := no_clade_contains B i j hib
      have recurse := ihA hia hT.1
      by_cases hja : j ∈ A.labels <;> by_cases hjb : j ∈ B.labels <;>
        simp [clades, separates, Tree.split, Tree.rootDist, hia, hja, hjb, zeroB] at recurse ⊢
      all_goals omega
    · have hib := hi.resolve_left hia
      have zeroA := no_clade_contains A i j hia
      have recurse := ihB hib hT.2.1
      by_cases hja : j ∈ A.labels <;> by_cases hjb : j ∈ B.labels <;>
        simp [clades, separates, Tree.split, Tree.rootDist, hia, hib, hja, hjb, zeroA] at recurse ⊢
      all_goals first | omega | exact (hT.2.2 j hja j hjb rfl).elim

private theorem weighted_clades {n : ℕ} (L : List (List (Fin n)))
    (hL : ∀ l ∈ L, l.Nodup) :
    (∑ ij ∈ orderedPairs n, (L.map (fun l => if separates ij.1 ij.2 l then 1 else 0)).sum) =
      (L.map (fun l => l.length * (n - l.length))).sum := by
  classical
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih (by intro c hc; exact hL c (List.mem_cons_of_mem l hc))]
    congr 1
    have hset : (orderedPairs n).filter (fun ij => separates ij.1 ij.2 l) =
        l.toFinset ×ˢ l.toFinsetᶜ := by
      ext ij
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, separates,
        Finset.mem_product, List.mem_toFinset, Finset.mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨fun e => h.2 (e ▸ h.1), h⟩⟩
    rw [← Finset.card_filter, hset, Finset.card_product, Finset.card_compl,
      List.toFinset_card_of_nodup (hL l (by simp))]
    simp

theorem split_sum_after_suppression {n : ℕ} (_hn : 3 ≤ n)
    (T : Tree (Fin n)) (hT : T.Valid) :
    splitSum T = terminalWiener T + T.rootProduct := by
  have sz := valid_size T hT
  have hsplit := weighted_clades (clades T) (clade_nodup T hT.1)
  have mapped : ((clades T).map (fun l => l.length * (n - l.length))).sum =
      (T.subtreeSizes.map (fun s => s * (n - s))).sum := by
    rw [← clade_sizes]
    simp [List.map_map, Function.comp_def]
  rw [mapped] at hsplit
  have summed : splitSum T = (T.subtreeSizes.map (fun s => s * (n - s))).sum := by
    rw [← hsplit]
    apply Finset.sum_congr rfl
    intro ij _
    simpa [hT.2 ij.2] using split_clades T ij.1 ij.2 (hT.2 ij.1) hT.1
  clear hsplit
  rw [summed]
  cases T with
  | leaf x =>
    simp only [Tree.leafCount] at sz
    subst n
    simp [Tree.subtreeSizes, terminalWiener, Tree.suppressedSizes, Tree.rootProduct]
  | fork A B =>
    simp only [Tree.leafCount] at sz
    have bold : B.subtreeSizes = B.leafCount :: B.subtreeSizes.drop 1 := by
      cases B <;> rfl
    simp only [Tree.subtreeSizes, sz, Nat.sub_self, Nat.mul_zero, List.map_cons, List.sum_cons,
      zero_add, List.map_append, List.sum_append, terminalWiener, Tree.suppressedSizes,
      Tree.rootProduct]
    conv_lhs => rw [bold, List.map_cons, List.sum_cons]
    rw [show n - B.leafCount = A.leafCount by omega]
    ring

private theorem subtree_size_bounds {α : Type} (T : Tree α) {s : ℕ}
    (hs : s ∈ T.subtreeSizes) : 0 < s ∧ s ≤ T.leafCount := by
  induction T with
  | leaf x =>
    simp [Tree.subtreeSizes] at hs
    subst s
    simp [Tree.leafCount]
  | fork A B ihA ihB =>
    simp only [Tree.subtreeSizes, List.mem_cons, List.mem_append] at hs
    simp only [Tree.leafCount]
    rcases hs with rfl | h | h
    · exact ⟨by have := leaf_count_pos A; omega, le_rfl⟩
    · exact ⟨(ihA h).1, by have := (ihA h).2; omega⟩
    · exact ⟨(ihB h).1, by have := (ihB h).2; omega⟩

private theorem subtree_sizes_length {α : Type} (T : Tree α) :
    T.subtreeSizes.length = 2 * T.leafCount - 1 := by
  induction T with
  | leaf x => rfl
  | fork A B ihA ihB =>
    have hA := leaf_count_pos A
    have hB := leaf_count_pos B
    simp only [Tree.leafCount, Tree.subtreeSizes, List.length_cons, List.length_append, ihA, ihB]
    omega

private theorem sum_steps (n a : ℕ) (ha : 2 * a ≤ n) :
    (∑ k ∈ Finset.range a, (n - 2 * k - 1)) = a * (n - a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    rw [show n - (a + 1) = n - a - 1 by omega, Nat.add_mul, one_mul,
      Nat.mul_sub_left_distrib a (n - a) 1, mul_one]
    have h : a ≤ a * (n - a) := by
      conv_lhs => rw [← mul_one a]
      exact Nat.mul_le_mul_left a (by omega)
    omega

private theorem split_weight_as_thresholds (n s : ℕ) (hs : s ≤ n) :
    s * (n - s) =
      ∑ k ∈ Finset.range (n / 2), if k < min s (n - s) then n - 2 * k - 1 else 0 := by
  have hmin : 2 * min s (n - s) ≤ n := by omega
  have hs' : min s (n - s) ≤ n / 2 := by omega
  have hfilter : ((Finset.range (n / 2)).filter (fun k => k < min s (n - s))) =
      Finset.range (min s (n - s)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilter, sum_steps _ _ hmin]
  by_cases h : s ≤ n - s
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), Nat.sub_sub_self hs, mul_comm]

private theorem summed_weights (n : ℕ) (xs : List ℕ) (hx : ∀ s ∈ xs, s ≤ n) :
    (xs.map (fun s => s * (n - s))).sum =
      ∑ k ∈ Finset.range (n / 2),
        (xs.filter (qualified n (k + 1))).length * (n - 2 * k - 1) := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [split_weight_as_thresholds n s (hx s (by simp)),
      ih (by intro j hj; exact hx j (List.mem_cons_of_mem s hj)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h : k < min s (n - s) ↔ k + 1 ≤ min s (n - s) := by omega
    by_cases h' : k + 1 ≤ min s (n - s)
    · simp [qualified, h, h', Nat.add_mul, Nat.add_comm]
    · simp [qualified, h, h']

theorem terminal_wiener_threshold_sum {n : ℕ} (hn : 3 ≤ n)
    (T : Tree (Fin n)) (hT : T.Valid) :
    terminalWiener T ≤
      ∑ k ∈ Finset.range (n / 2),
        (if k = 0 then 2 * n - 3 else n - 2 * (k + 1) + 1) * (n - 2 * k - 1) := by
  have sz := valid_size T hT
  have counts : T.suppressedSizes.length = 2 * n - 3 := by
    cases T with
    | leaf x =>
      simp [Tree.leafCount] at sz
      simp [← sz, Tree.suppressedSizes]
    | fork A B =>
      have pA := leaf_count_pos A
      have pB := leaf_count_pos B
      simp only [Tree.leafCount] at sz
      simp only [Tree.suppressedSizes, List.length_append, List.length_drop, subtree_sizes_length]
      omega
  have within (s : ℕ) (hs : s ∈ T.suppressedSizes) : 0 < s ∧ s < n := by
    cases T with
    | leaf x => simp [Tree.suppressedSizes] at hs
    | fork A B =>
      have pA := leaf_count_pos A
      have pB := leaf_count_pos B
      simp only [Tree.leafCount] at sz
      simp only [Tree.suppressedSizes, List.mem_append] at hs
      rcases hs with hA | hB
      · obtain ⟨hp, hb⟩ := subtree_size_bounds A hA
        exact ⟨hp, by omega⟩
      · obtain ⟨hp, hb⟩ := subtree_size_bounds B (List.mem_of_mem_drop hB)
        exact ⟨hp, by omega⟩
  unfold terminalWiener
  rw [summed_weights n _ (by intro s hs; exact (within s hs).2.le)]
  apply Finset.sum_le_sum
  intro k hk
  apply Nat.mul_le_mul_right
  by_cases hz : k = 0
  · subst k
    simpa [counts] using List.length_filter_le (p := qualified n (0 + 1)) T.suppressedSizes
  · simp only [hz, ↓reduceIte]
    exact threshold_bound T hT (by omega) (by simpa using Finset.mem_range.mp hk)

private theorem zero_depth_labels {α : Type} [DecidableEq α] (T : Tree α) (i : α)
    (hi : i ∈ T.labels) (hd : T.rootDist i = 0) : T.labels = [i] := by
  cases T with
  | leaf a =>
    simp [Tree.labels] at hi
    simp [Tree.labels, hi]
  | fork A B =>
    simp only [Tree.rootDist] at hd
    split at hd <;> omega

private theorem cross_cherry {α : Type} [DecidableEq α] (A B : Tree α) (i j : α)
    (hi : i ∈ A.labels) (hj : j ∈ B.labels) (hja : j ∉ A.labels)
    (h : (Tree.fork A B).split i j = 1 ∧ (Tree.fork A B).split j i = 1) :
    A.labels = [i] ∧ B.labels = [j] := by
  simp [Tree.split, hi, hja] at h
  exact ⟨zero_depth_labels A i hi h.1, zero_depth_labels B j hj h.2⟩

private theorem cherry_unique {α : Type} [DecidableEq α] (T : Tree α) (i j k : α)
    (hi : i ∈ T.labels) (hj : j ∈ T.labels) (hk : k ∈ T.labels)
    (hij : i ≠ j) (hik : i ≠ k)
    (h1 : T.split i j = 1 ∧ T.split j i = 1)
    (h2 : T.split i k = 1 ∧ T.split k i = 1) : j = k := by
  induction T with
  | leaf a =>
    simp only [Tree.labels, List.mem_singleton] at hi hj
    exact (hij (hi.trans hj.symm)).elim
  | fork A B ihA ihB =>
    simp only [Tree.labels, List.mem_append] at hi hj hk
    by_cases hia : i ∈ A.labels <;> by_cases hja : j ∈ A.labels <;>
      by_cases hka : k ∈ A.labels
    · exact ihA hia hja hka (by simpa [Tree.split, hia, hja] using h1)
        (by simpa [Tree.split, hia, hka] using h2)
    · have h := (cross_cherry A B i k hia (hk.resolve_left hka) hka h2).1
      have e : j = i := by simpa [h] using hja
      exact (hij e.symm).elim
    · have h := (cross_cherry A B i j hia (hj.resolve_left hja) hja h1).1
      have e : k = i := by simpa [h] using hka
      exact (hik e.symm).elim
    · have h := (cross_cherry A B i j hia (hj.resolve_left hja) hja h1).2
      have e : k = j := by simpa [h] using hk.resolve_left hka
      exact e.symm
    · have h := (cross_cherry A B j i hja (hi.resolve_left hia) hia h1.symm).1
      have e : k = j := by simpa [h] using hka
      exact e.symm
    · have h := (cross_cherry A B j i hja (hi.resolve_left hia) hia h1.symm).2
      have e : k = i := by simpa [h] using hk.resolve_left hka
      exact (hik e.symm).elim
    · have h := (cross_cherry A B k i hka (hi.resolve_left hia) hia h2.symm).2
      have e : j = i := by simpa [h] using hj.resolve_left hja
      exact (hij e.symm).elim
    · exact ihB (hi.resolve_left hia) (hj.resolve_left hja) (hk.resolve_left hka)
        (by simpa [Tree.split, hia, hja] using h1) (by simpa [Tree.split, hia, hka] using h2)

private theorem positive_depth {α : Type} [DecidableEq α] (T : Tree α) (i : α)
    (ht : 2 ≤ T.leafCount) : 0 < T.rootDist i := by
  cases T with
  | leaf x => simp [Tree.leafCount] at ht
  | fork A B =>
    simp only [Tree.rootDist]
    split <;> omega

theorem root_overlap_bound {n : ℕ} (_hn : 3 ≤ n)
    (T U : Tree (Fin n)) (hT : T.Valid) (hU : U.Valid) :
    rootExcess T ≤ overlap T U ∧
      (0 < rootExcess T → rootExcess T < overlap T U) := by
  classical
  have sz := valid_size T hT
  cases T with
  | leaf x => simp [rootExcess, Tree.rootProduct]
  | fork A B =>
    simp only [Tree.leafCount] at sz
    have posA := leaf_count_pos A
    have posB := leaf_count_pos B
    by_cases ha : 2 ≤ A.leafCount
    swap
    · have h : A.leafCount = 1 := by omega
      have zero : rootExcess (.fork A B : Tree (Fin n)) = 0 := by
        simp [rootExcess, Tree.rootProduct, h]
        omega
      simp [zero]
    by_cases hb : 2 ≤ B.leafCount
    swap
    · have h : B.leafCount = 1 := by omega
      have zero : rootExcess (.fork A B : Tree (Fin n)) = 0 := by
        simp [rootExcess, Tree.rootProduct, h]
        omega
      simp [zero]
    have hN := hT.1
    rw [Tree.labels, List.nodup_append] at hN
    let L := A.labels.toFinset
    let R := B.labels.toFinset
    have cardL : L.card = A.leafCount := (List.toFinset_card_of_nodup hN.1).trans (count_leaves A)
    have cardR : R.card = B.leafCount := (List.toFinset_card_of_nodup hN.2.1).trans (count_leaves B)
    have noCross {i j : Fin n} (hi : i ∈ L) (hj : j ∈ R) : i ≠ j :=
      hN.2.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
    let charge := fun ij : Fin n × Fin n =>
      min ((Tree.fork A B).split ij.1 ij.2 - 1) (U.split ij.1 ij.2 - 1)
    have xbound (i : Fin n) (hi : i ∈ L) :
        R.card - 1 ≤ ∑ j ∈ R, (charge (i, j) + charge (j, i)) := by
      let cherries := R.filter fun j => U.split i j = 1 ∧ U.split j i = 1
      have cardCherries : cherries.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro j hj k hk
        obtain ⟨hjR, hjc⟩ := Finset.mem_filter.mp hj
        obtain ⟨hkR, hkc⟩ := Finset.mem_filter.mp hk
        exact cherry_unique U i j k (hU.2 i) (hU.2 j) (hU.2 k)
          (noCross hi hjR) (noCross hi hkR) hjc hkc
      have cardOthers : R.card - 1 ≤ (R \ cherries).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        exact Nat.sub_le_sub_left cardCherries R.card
      have one_j (j : Fin n) (hj : j ∈ R \ cherries) : 1 ≤ charge (i, j) + charge (j, i) := by
        obtain ⟨hjR, hjc⟩ := Finset.mem_sdiff.mp hj
        have hij := noCross hi hjR
        have u1 := directed_pos U (hU.2 i) (hU.2 j) hij
        have u2 := directed_pos U (hU.2 j) (hU.2 i) hij.symm
        have t1 := positive_depth A i ha
        have t2 := positive_depth B j hb
        have hjA : j ∉ A.labels := fun hm => hN.2.2 j hm j (List.mem_toFinset.mp hjR) rfl
        have hiA : i ∈ A.labels := List.mem_toFinset.mp hi
        have no : ¬ (U.split i j = 1 ∧ U.split j i = 1) :=
          fun h => hjc (Finset.mem_filter.mpr ⟨hjR, h⟩)
        simp only [charge, Tree.split, hiA, hjA, ↓reduceIte]
        rcases not_and_or.mp no with h | h <;> omega
      calc
        _ ≤ (R \ cherries).card := cardOthers
        _ = ∑ _j ∈ R \ cherries, (1 : ℕ) := by simp
        _ ≤ ∑ j ∈ R \ cherries, (charge (i, j) + charge (j, i)) := Finset.sum_le_sum one_j
        _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have boundary : (L ×ˢ R) ∪ (R ×ˢ L) ⊆ orderedPairs n := by
      intro ij hij
      simp only [Finset.mem_union, Finset.mem_product] at hij
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hij.elim (fun h => noCross h.1 h.2) (fun h => (noCross h.2 h.1).symm)
    have sep : Disjoint (L ×ˢ R) (R ×ˢ L) := by
      refine Finset.disjoint_left.mpr ?_
      intro ij h1 h2
      exact noCross (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1 rfl
    have cross : L.card * (R.card - 1) ≤ overlap (.fork A B) U := by
      calc
        _ = ∑ _i ∈ L, (R.card - 1) := by simp
        _ ≤ ∑ i ∈ L, ∑ j ∈ R, (charge (i, j) + charge (j, i)) := Finset.sum_le_sum xbound
        _ = ∑ ij ∈ (L ×ˢ R) ∪ (R ×ˢ L), charge ij := by
          rw [Finset.sum_union sep, Finset.sum_product, Finset.sum_product]
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := L) (t := R) (f := fun i j => charge (j, i))]
        _ ≤ _ := Finset.sum_le_sum_of_subset boundary
    rw [cardL, cardR, Nat.mul_sub_left_distrib, mul_one] at cross
    simp only [rootExcess, Tree.rootProduct]
    have hsmall : A.leafCount ≤ A.leafCount * B.leafCount :=
      Nat.le_mul_of_pos_right _ posB
    omega

private theorem square_telescoping (q : ℤ) (m : ℕ) :
    6 * (∑ k ∈ Finset.range m, (q - 2 * (k : ℤ) - 1)^2) + 2 * (m : ℤ) =
      q^3 - (q - 2 * (m : ℤ))^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linear_combination ih

private def wiener_cap (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2),
    (if k = 0 then 2 * n - 3 else n - 2 * (k + 1) + 1) * (n - 2 * k - 1)

private theorem wiener_cap_scaled {n : ℕ} (hn : 3 ≤ n) :
    (6 : ℤ) * wiener_cap n = (n : ℤ)^3 + 6 * (n : ℤ)^2 - 19 * n + 12 := by
  let m := n / 2 - 1
  have hm : n / 2 = m + 1 := by omega
  unfold wiener_cap
  rw [hm, Finset.sum_range_succ']
  have step (k : ℕ) (hk : k ∈ Finset.range m) :
      (↑((if k + 1 = 0 then 2 * n - 3 else n - 2 * (k + 1 + 1) + 1) *
          (n - 2 * (k + 1) - 1)) : ℤ) = ((n : ℤ) - 2 - 2 * (k : ℤ) - 1)^2 := by
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    have hk' := Finset.mem_range.mp hk
    have h1 : 2 * (k + 1 + 1) ≤ n := by omega
    have h2 : 2 * (k + 1) ≤ n := by omega
    have h3 : 1 ≤ n - 2 * (k + 1) := by omega
    rw [Int.natCast_mul, Int.natCast_add, Int.ofNat_sub h1, Int.ofNat_sub h3, Int.ofNat_sub h2]
    push_cast
    ring
  push_cast
  simp only [tsub_zero]
  rw [Int.ofNat_sub (by omega : 3 ≤ 2 * n), Int.ofNat_sub (by omega : 1 ≤ n)]
  have total : (∑ k ∈ Finset.range m,
        (↑((if k + 1 = 0 then 2 * n - 3 else n - 2 * (k + 1 + 1) + 1) *
          (n - 2 * (k + 1) - 1)) : ℤ)) =
        ∑ k ∈ Finset.range m, ((n : ℤ) - 2 - 2 * (k : ℤ) - 1)^2 :=
    Finset.sum_congr rfl step
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at total
  push_cast at total
  rw [total]
  have residual : ((n : ℤ) - 2 - 2 * (m : ℤ))^3 = (n : ℤ) - 2 - 2 * (m : ℤ) := by
    have hb : (n : ℤ) - 2 - 2 * (m : ℤ) = 0 ∨ (n : ℤ) - 2 - 2 * (m : ℤ) = 1 := by
      omega
    rcases hb with h | h <;> rw [h] <;> norm_num
  have h := square_telescoping ((n : ℤ) - 2) m
  rw [residual] at h
  push_cast
  linear_combination h

private theorem nodal_upper_bound_nontrivial {n : ℕ} (hn : 3 ≤ n) (T U : Tree (Fin n))
    (hT : T.Valid) (hU : U.Valid) : nodal T U ≤ diameterValue n := by
  have overlapSym : overlap U T = overlap T U := by simp [overlap, min_comm]
  have hTroot := (root_overlap_bound hn T U hT hU).1
  have hUroot := (root_overlap_bound hn U T hU hT).1
  rw [overlapSym] at hUroot
  have hTsplit := split_sum_after_suppression hn T hT
  have hUsplit := split_sum_after_suppression hn U hU
  have hform := nodal_overlap_identity T U hT hU
  have hroots : T.rootProduct + U.rootProduct ≤ 2 * (n - 1) + 2 * overlap T U := by
    unfold rootExcess at hTroot hUroot
    omega
  have hTweight : terminalWiener T ≤ wiener_cap n := terminal_wiener_threshold_sum hn T hT
  have hUweight : terminalWiener U ≤ wiener_cap n := terminal_wiener_threshold_sum hn U hU
  have mainCalc :
      nodal T U + 2 * n * (n - 1) ≤ 2 * wiener_cap n + 2 * (n - 1) := by omega
  have castCalc : (nodal T U : ℤ) + 2 * (n : ℤ) * ((n : ℤ) - 1) ≤
      2 * wiener_cap n + 2 * ((n : ℤ) - 1) := by
    have casted := Int.ofNat_le.mpr mainCalc
    push_cast [Int.ofNat_sub (by omega : 1 ≤ n)] at casted
    exact casted
  have scale := wiener_cap_scaled hn
  have intBound : 3 * (nodal T U : ℤ) ≤ (n : ℤ)^3 + 6 - 7 * n := by
    nlinarith only [castCalc, scale]
  have poly : 7 * n ≤ n^3 + 6 := by
    have positive : (0 : ℤ) ≤ 3 * (nodal T U : ℤ) := by positivity
    exact_mod_cast (show 7 * (n : ℤ) ≤ (n : ℤ)^3 + 6 by omega)
  unfold diameterValue
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2
  apply Int.ofNat_le.mp
  push_cast [Int.ofNat_sub poly]
  nlinarith only [intBound]

private theorem split_two (T : Tree (Fin 2)) (hT : T.Valid) {i j : Fin 2} (hne : i ≠ j) :
    T.split i j = 1 := by
  have sz := valid_size T hT
  cases T with
  | leaf x => simp [Tree.leafCount] at sz
  | fork A B =>
    have posA := leaf_count_pos A
    have posB := leaf_count_pos B
    simp only [Tree.leafCount] at sz
    cases A with
    | fork C D =>
      have hp := leaf_count_pos C
      have hq := leaf_count_pos D
      simp only [Tree.leafCount] at sz
      omega
    | leaf a =>
      cases B with
      | fork C D =>
        have hp := leaf_count_pos C
        have hq := leaf_count_pos D
        simp only [Tree.leafCount] at sz
        omega
      | leaf b =>
        have hd : a ≠ b := by
          have hl := hT.1
          simpa [Tree.labels, List.nodup_cons] using hl
        have hi : i = a ∨ i = b := by simpa [Tree.labels] using hT.2 i
        have hj : j = a ∨ j = b := by simpa [Tree.labels] using hT.2 j
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp_all [Tree.split, Tree.labels, Tree.rootDist, ne_comm]

theorem nodal_upper_bound {n : ℕ} (hn : 1 ≤ n) (T U : Tree (Fin n))
    (hT : T.Valid) (hU : U.Valid) : nodal T U ≤ diameterValue n := by
  by_cases h3 : 3 ≤ n
  · exact nodal_upper_bound_nontrivial h3 T U hT hU
  · have h : n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl
    · have pairs : orderedPairs 1 = ∅ := Finset.card_eq_zero.mp (by rw [ordered_card])
      simp [nodal, pairs]
    · have zero : nodal T U = 0 := by
        unfold nodal
        apply Finset.sum_eq_zero
        intro ij hij
        have hne : ij.1 ≠ ij.2 := by simpa [orderedPairs] using hij
        simp [split_two T hT hne, split_two U hU hne]
      simp [zero]

end NodalDiameter
