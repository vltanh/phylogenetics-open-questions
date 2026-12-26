module
public import FanConflicts.Balls
public section
open scoped Classical

namespace FanConflicts

@[simp] private theorem cluster_contains_left {n : ℕ} (H : Hierarchy n) (i j : Fin n) :
    i ∈ cluster H i j := by
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun _ _ hi _ => hi

@[simp] private theorem cluster_contains_right {n : ℕ} (H : Hierarchy n) (i j : Fin n) :
    j ∈ cluster H i j := by
  simp [cluster]

private theorem cluster_symm {n : ℕ} (H : Hierarchy n) (i j : Fin n) :
    cluster H i j = cluster H j i := by
  ext k
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h C hC h₁ h₂ <;> exact h C hC h₂ h₁

private theorem cluster_subset {n : ℕ} {H : Hierarchy n} {i j : Fin n} {C : Finset (Fin n)}
    (hC : C ∈ H) (hi : i ∈ C) (hj : j ∈ C) : cluster H i j ⊆ C := by
  intro x hx
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx C hC hi hj

private theorem comparable {n : ℕ} {H : Hierarchy n} (hH : tree H)
    {C K : Finset (Fin n)} (hC : C ∈ H) (hK : K ∈ H)
    {i : Fin n} (hiC : i ∈ C) (hiK : i ∈ K) : C ⊆ K ∨ K ⊆ C := by
  rcases hH.2.2.2 C hC K hK with h | h | hd
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (Finset.disjoint_left.mp hd hiC hiK)

private theorem cluster_mem {n : ℕ} {H : Hierarchy n} (hH : tree H) (i j : Fin n) :
    cluster H i j ∈ H := by
  let candidates := H.filter (fun C => i ∈ C ∧ j ∈ C)
  have hUniv : Finset.univ ∈ candidates := by simp [candidates, hH.1]
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨_, hUniv⟩
  obtain ⟨hCH, hi, hj⟩ := Finset.mem_filter.mp hC
  suffices cluster H i j = C by rwa [this]
  apply Finset.Subset.antisymm (cluster_subset hCH hi hj)
  intro x hx
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  intro K hK hiK hjK
  have hK' : K ∈ candidates := Finset.mem_filter.mpr ⟨hK, hiK, hjK⟩
  rcases comparable hH hCH hK hi hiK with hCK | hKC
  · exact hCK hx
  · have heq := Finset.eq_of_subset_of_card_le hKC (hmin _ hK')
    rwa [heq]

private theorem cluster_self {n : ℕ} {H : Hierarchy n} (hH : tree H) (i : Fin n) :
    cluster H i i = {i} := by
  apply Finset.Subset.antisymm
  · exact cluster_subset (hH.2.1 i) (by simp) (by simp)
  · simpa using cluster_contains_left H i i

private theorem card_cluster_le {n : ℕ} (H : Hierarchy n) (i j : Fin n) :
    (cluster H i j).card ≤ n := by simpa using Finset.card_le_univ (cluster H i j)

private theorem two_le_card_cluster {n : ℕ} (H : Hierarchy n) {i j : Fin n} (hne : i ≠ j) :
    2 ≤ (cluster H i j).card := by
  have h : ({i,j} : Finset (Fin n)) ⊆ cluster H i j := by
    simp [Finset.insert_subset_iff]
  simpa [hne] using Finset.card_le_card h

private theorem encode_anti {n : ℕ} (H : Hierarchy n) {i j k l : Fin n}
    (h : cluster H i j ⊆ cluster H k l) : encode H k l ≤ encode H i j := by
  exact Nat.sub_le_sub_left (Finset.card_le_card h) n

/-- Cardinalities of least common ancestor clusters reverse the order of containment. -/
theorem admissible_encode {n : ℕ} {H : Hierarchy n} (hH : tree H) : admissible (encode H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [encode, cluster_symm H i j]
  · intro i
    simp [encode, cluster_self hH]
  · intro i j hne
    unfold encode
    have h := two_le_card_cluster H hne
    omega
  · intro i j k
    have hij := cluster_mem hH i j
    have hjk := cluster_mem hH j k
    rcases comparable hH hij hjk (cluster_contains_right H i j) (cluster_contains_left H j k) with h | h
    · have hsub := cluster_subset hjk (h (cluster_contains_left H i j)) (cluster_contains_right H j k)
      exact le_trans (min_le_right _ _) (encode_anti H hsub)
    · have hsub := cluster_subset hij (cluster_contains_left H i j) (h (cluster_contains_right H j k))
      exact le_trans (min_le_left _ _) (encode_anti H hsub)

private theorem ball_encode {n : ℕ} {H : Hierarchy n} (hH : tree H) (i j : Fin n) :
    ball (encode H) i j = cluster H i j := by
  ext x
  rw [mem_ball]
  constructor
  · intro h
    have hix := cluster_mem hH i x
    have hij := cluster_mem hH i j
    rcases comparable hH hix hij (cluster_contains_left H i x) (cluster_contains_left H i j) with hsub | hsub
    · exact hsub (cluster_contains_right H i x)
    · have hc : (cluster H i x).card ≤ (cluster H i j).card := by
        unfold encode at h
        have hix_le := card_cluster_le H i x
        have hij_le := card_cluster_le H i j
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub hc
      rw [heq]
      exact cluster_contains_right H i x
  · intro hx
    exact encode_anti H (cluster_subset (cluster_mem hH i j) (cluster_contains_left H i j) hx)

private theorem cluster_pair {n : ℕ} {H : Hierarchy n} (hH : tree H) {C : Finset (Fin n)}
    (hC : C ∈ H) : ∃ i j, C = cluster H i j := by
  obtain ⟨i, hi⟩ := hH.2.2.1 C hC
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image C (fun x => (cluster H i x).card) ⟨i, hi⟩
  refine ⟨i, j, Finset.Subset.antisymm ?_ (cluster_subset hC hi hj)⟩
  intro x hx
  have hxi := cluster_mem hH i x
  have hji := cluster_mem hH i j
  rcases comparable hH hxi hji (cluster_contains_left H i x) (cluster_contains_left H i j) with h | h
  · exact h (cluster_contains_right H i x)
  · have heq := Finset.eq_of_subset_of_card_le h (hmax x hx)
    rw [heq]
    exact cluster_contains_right H i x

/-- Every cluster of a hierarchy is its smallest cluster containing a suitable leaf pair. -/
theorem decode_encode {n : ℕ} {H : Hierarchy n} (hH : tree H) : decode (encode H) = H := by
  ext C
  simp only [mem_decode, ball_encode hH]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact cluster_mem hH i j
  · exact cluster_pair hH

end FanConflicts
