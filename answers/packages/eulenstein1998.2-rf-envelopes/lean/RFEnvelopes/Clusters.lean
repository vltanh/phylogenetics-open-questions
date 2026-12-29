import RFEnvelopes.Witnesses
namespace RFEnvelopes.Tree

theorem comb_clusters (n : ℕ) :
    (comb n).clusters =
      (Finset.range (n+1)).image (fun a => ({a} : Finset ℕ)) ∪
      (Finset.range n).image (fun j => Finset.range (j+2)) := by
  induction n with
  | zero => simp [comb, clusters]
  | succ n ih =>
      have hr : ({n+1} : Finset ℕ) ∪ Finset.range (n+1) = Finset.range (n+2) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range]
        omega
      simp only [comb, clusters, labels, comb_labels, hr, ih]
      simp only [Finset.range_add_one, Finset.image_insert]
      ext A
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto

theorem marked_clusters (x n : ℕ) :
    (markedComb x n).clusters =
      (insert x (Finset.range (n+1))).image (fun a => ({a} : Finset ℕ)) ∪
      (Finset.range (n+1)).image (fun j => insert x (Finset.range (j+1))) := by
  induction n with
  | zero => ext; simp [markedComb, clusters, labels, Finset.insert_comm, Finset.union_comm, or_comm, or_left_comm, or_assoc]
  | succ n ih =>
      have hr : ({n+1} : Finset ℕ) ∪ insert x (Finset.range (n+1)) =
          insert x (Finset.range (n+2)) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_range]
        omega
      simp only [markedComb, clusters, labels, marked_labels, hr, ih]
      simp only [Finset.range_add_one, Finset.image_insert, Finset.insert_comm x (n+1)]
      ext A
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto

private theorem marked_prefix_card (k j : ℕ) (h : j ≤ k) :
    (insert (k+1) (Finset.range (j+1))).card = j+2 := by
  rw [Finset.card_insert_of_notMem]
  · simp
  · simp only [Finset.mem_range]
    omega

private theorem marked_prefix_noncommon (k j : ℕ) (hj : j < k) :
    insert (k+1) (Finset.range (j+1)) ∉ (comb (k+1)).clusters := by
  rw [comb_clusters]
  intro hm
  rcases Finset.mem_union.mp hm with hs | hp
  · obtain ⟨a, _, he⟩ := Finset.mem_image.mp hs
    have hc := congrArg Finset.card he
    simp only [Finset.card_singleton, marked_prefix_card k j (by omega)] at hc
    omega
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hp
    have hmem : k+1 ∈ Finset.range (i+2) := by rw [he]; simp
    have hc := congrArg Finset.card he
    simp only [Finset.card_range, marked_prefix_card k j (by omega)] at hc
    simp only [Finset.mem_range] at hi hmem
    omega

/-- The explicit extremizer has exactly k noncommon clusters. -/
theorem upper_cluster_difference (k : ℕ) :
    (markedComb (k+1) k).clusters \ (comb (k+1)).clusters =
      (Finset.range k).image (fun j => insert (k+1) (Finset.range (j+1))) := by
  ext A
  constructor
  · intro h
    rcases Finset.mem_sdiff.mp h with ⟨hg, hs⟩
    rw [marked_clusters] at hg
    rcases Finset.mem_union.mp hg with hsingle | hprefix
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsingle
      exfalso
      apply hs
      rw [comb_clusters]
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨a, ?_, rfl⟩
      simpa only [Finset.range_add_one] using ha
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hprefix
      have hjk : j < k := by
        simp only [Finset.mem_range] at hj
        by_contra hn
        have he : j = k := by omega
        subst j
        apply hs
        rw [comb_clusters]
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨k, by simp, by simp only [Finset.range_add_one]⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, rfl⟩
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    have hjk : j < k := Finset.mem_range.mp hj
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, marked_prefix_noncommon k j hjk⟩
    rw [marked_clusters]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

theorem upper_halfRF (k : ℕ) : halfRF (markedComb (k+1) k) (comb (k+1)) = k := by
  rw [halfRF, upper_cluster_difference, Finset.card_image_of_injOn]
  · exact Finset.card_range k
  · intro i hi j hj he
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hc := congrArg Finset.card he
    rw [marked_prefix_card k i hik, marked_prefix_card k j hjk] at hc
    omega

/-- Exact attainable upper envelopes, on actual labelled trees. -/
theorem upper_witness (k : ℕ) :
    SameTaxa (markedComb (k+1) k) (comb (k+1)) ∧
    halfRF (markedComb (k+1) k) (comb (k+1)) = k ∧
    2 * intermediates (comb (k+1)) (markedComb (k+1) k) = (k : ℤ)*(k+3) ∧
    2 * crossings (comb (k+1)) (markedComb (k+1) k) = (k : ℤ)*(k+3) ∧
    2 * loss (comb (k+1)) (markedComb (k+1) k) = (k : ℤ)*(k+5) :=
  ⟨(upperComponent k).same, upper_halfRF k, upper_scores k⟩

end RFEnvelopes.Tree
