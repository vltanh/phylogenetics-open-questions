module

public import HammingPartitions.TreeModel

/-! A tip edge alone suffices when uniformly positive. An incoming edge of
the parent can serve in its place. Number the internal edges in ancestral
order, with an extra edge above the root. -/

@[expose] public noncomputable section

namespace HammingPartitions

variable {n e : ℕ}

/-- Witness from terminal edges. Paper `main`. -/
theorem pendant_paths (path : Paths n e) (u : Fin e → ℝ)
    (leaf : Fin n → Fin e) (τ : ℝ)
    (hp : ∀ i, ∃ B, path i = leaf i :: B)
    (hl : ∀ i j, leaf i ∈ path j → i = j) (hu : ∀ i, τ ≤ u (leaf i)) :
    freshPaths path u id τ := by
  intro i
  obtain ⟨B,hB⟩ := hp i
  refine ⟨[leaf i], B, hB, ?_, ?_⟩
  · intro j hj a ha h
    have he : a = leaf i := by simpa using ha
    exact hj.ne (hl i j (he ▸ h)).symm
  · simpa using hu i

/-- Witness from the edges entering leaf parents. Paper `ext:paths`. -/
theorem parent_paths (path : Paths n e) (u : Fin e → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1)
    (leaf parent : Fin n → Fin e) (τ : ℝ) (d : ℕ)
    (hp : ∀ i, ∃ B, path i = leaf i :: parent i :: B)
    (hl : ∀ i j, leaf i ∈ path j → i = j)
    (ha : ∀ i j, parent i ∈ path j → parent i ≤ parent j)
    (hf : ∀ i, τ ≤ u (parent i))
    (hd : ∀ a, (Finset.univ.filter fun i => parent i = a).card ≤ d) :
    ∃ (m : ℕ) (order : Fin m → Fin n), n ≤ d * m ∧ freshPaths path u order τ := by
  let S := Finset.univ.image parent
  let π := S.orderEmbOfFin (k := S.card) rfl
  have hit (j : Fin S.card) : ∃ i, parent i = π j := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem rfl j)
    exact ⟨i, hi⟩
  choose order horder using hit
  refine ⟨S.card, order, ?_, ?_⟩
  · have hmap : ∀ a ∈ Finset.univ, parent a ∈ S :=
      fun a h => Finset.mem_image_of_mem parent h
    simpa using Finset.card_le_mul_card_image_of_maps_to hmap d (fun b _ => hd b)
  intro i
  obtain ⟨B,hB⟩ := hp (order i)
  refine ⟨[leaf (order i), parent (order i)],B,hB, ?_, ?_⟩
  · intro j hj a hx hy
    have hlt : parent (order j) < parent (order i) := by
      rw [horder, horder]
      exact π.strictMono hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hlt.ne (congrArg parent (hl _ _ hy).symm)
    · exact hlt.not_ge (ha _ _ hy)
  · by_cases heq : leaf (order i) = parent (order i)
    · simpa [heq] using hf (order i)
    · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.prod_pair heq]
      have h1 := (hu (leaf (order i))).1
      have h2 := (hu (parent (order i))).2
      nlinarith [hf (order i)]

end HammingPartitions
