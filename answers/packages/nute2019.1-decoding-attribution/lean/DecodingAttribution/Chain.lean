module
public import DecodingAttribution.Defs

@[expose] public noncomputable section
namespace DecodingAttribution

private lemma pair_index {m : ℕ} (E : Alignment m) (x y : Residue m)
    (h : (x, y) ∈ pairs E) : ∃ p : Fin E.length, x ∈ E.get p ∧ y ∈ E.get p := by
  suffices ∃ C ∈ E, x ∈ C ∧ y ∈ C by
    obtain ⟨C, hC, hx, hy⟩ := this
    obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hC
    exact ⟨p, hx, hy⟩
  induction E with
  | nil => simp [pairs] at h
  | cons C E ih =>
    rw [pairs, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨C, List.mem_cons_self, Finset.mem_product.mp (Finset.mem_filter.mp h).1⟩
    · obtain ⟨D, hD, pair⟩ := ih h
      exact ⟨D, List.mem_cons_of_mem _ hD, pair⟩

private lemma row_increases {m : ℕ} {lengths : Counts m} {E : Alignment m}
    (h : Valid lengths E) {a : Fin m} {i k : ℕ} {p q : Fin E.length}
    (lt : p < q) (hi : (a, i) ∈ E.get p) (hk : (a, k) ∈ E.get q) : i < k := by
  have ordered : List.Pairwise (· < ·) (rowTrace a E) := by
    rw [h.2 a]
    exact List.pairwise_lt_range
  unfold rowTrace at ordered
  have across := List.pairwise_iff_get.mp (List.pairwise_flatMap.mp ordered).2 p q lt
  exact across i (List.mem_map.mpr ⟨(a, i), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hi, rfl⟩), rfl⟩)
    k (List.mem_map.mpr ⟨(a, k), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hk, rfl⟩), rfl⟩)

theorem pair_order {m : ℕ} (lengths : Counts m) (E : Alignment m) (h : Valid lengths E)
    (a b : Fin m) (i j k l : ℕ) (hij : ((a, i), (b, j)) ∈ pairs E)
    (hkl : ((a, k), (b, l)) ∈ pairs E) :
    (i < k ∧ j < l) ∨ (i = k ∧ j = l) ∨ (k < i ∧ l < j) := by
  obtain ⟨p, hi, hj⟩ := pair_index E _ _ hij
  obtain ⟨q, hk, hl⟩ := pair_index E _ _ hkl
  rcases lt_trichotomy p q with lt | rfl | lt
  · exact Or.inl ⟨row_increases h lt hi hk, row_increases h lt hj hl⟩
  · have unique := (h.1 (E.get p) (List.get_mem E p)).2
    exact Or.inr (Or.inl ⟨congrArg Prod.snd (unique _ hi _ hk rfl),
      congrArg Prod.snd (unique _ hj _ hl rfl)⟩)
  · exact Or.inr (Or.inr ⟨row_increases h lt hk hi, row_increases h lt hl hj⟩)

end DecodingAttribution
