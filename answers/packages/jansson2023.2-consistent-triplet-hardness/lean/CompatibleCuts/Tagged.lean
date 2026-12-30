module

public import CompatibleCuts.Balance

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tag_separates (T : Finset (V × V)) (H : Hierarchy V)
    (hH : IsTree H) {u v : V} (h : Tagged T H u v) :
    pairClade H hH u ≠ univ ∧ pairClade H hH u ≠ pairClade H hH v := by
  obtain ⟨B, hB, hu, hub, hv⟩ := h
  have hsub := (pairClade_spec H hH u).2.2.2 B hB hu hub
  have key (b : Bool) : (v,b) ∈ pairClade H hH v := by
    cases b
    · exact (pairClade_spec H hH v).2.1
    · exact (pairClade_spec H hH v).2.2.1
  constructor
  · intro heq
    exact hv (hsub (heq.symm ▸ mem_univ _))
  · intro heq
    exact hv (hsub (heq.symm ▸ key _))

theorem tagged_two_extract (T E : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H)
    (hcard : H.card = 2) : ∃ c : V → Fin 2, taggedScore T H E ≤ cutScore E c := by
  classical
  let c : V → Fin 2 := fun v => if pairClade H hH v = univ then 0 else 1
  have flip {u v : V} (h : Tagged T H u v) : c u = 1 ∧ c v = 0 := by
    obtain ⟨hu, huv⟩ := tag_separates T H hH h
    have hv : pairClade H hH v = univ := by
      obtain ⟨A, _, eq⟩ := two_node_form H hH hcard
      have mem (w : V) : pairClade H hH w ∈ ({univ, A} : Hierarchy V) :=
        mem_of_subset (le_of_eq eq) (pairClade_spec H hH w).1
      have mu := mem u
      have mv := mem v
      rw [mem_insert, mem_singleton] at mu mv
      exact mv.resolve_right (fun e => huv ((mu.resolve_left hu).trans e.symm))
    simp [c, hu, hv]
  refine ⟨c, sum_le_sum fun e _ => ?_⟩
  by_cases p : Tagged T H e.1 e.2
  · obtain ⟨hu,hv⟩ := flip p
    have np : ¬ Tagged T H e.2 e.1 := fun h => by simpa [hv] using (flip h).1
    simp [indicator,p,np,hu,hv]
  · by_cases r : Tagged T H e.2 e.1
    · simp [indicator, p, r, (flip r).1, (flip r).2]
    · simp [indicator, p, r]

theorem tags_on_blocks {C : Type*} [DecidableEq C] (c : V → C)
    (H : Hierarchy V) (hc : ∀ A ∈ H, A = univ ∨ ∃ i, A = block c i)
    (T : Finset (V × V)) (u v : V) : Tagged T H u v ↔ PrivateDisplay H u v := by
  have eq (A : Finset (Taxon V)) (hA : A ∈ H) (b : Bool) :
      (v,b) ∈ A ↔ (v,false) ∈ A := by
    rcases hc A hA with rfl | ⟨i,rfl⟩ <;> simp
  constructor
  · rintro ⟨A, h, x, y, z⟩
    exact ⟨A, h, x, y, fun hv => z ((eq A h _).2 hv)⟩
  · rintro ⟨A, h, x, y, z⟩
    exact ⟨A, h, x, y, fun hv => z ((eq A h _).1 hv)⟩

theorem tag_blocks_score {C : Type*} [DecidableEq C] (c : V → C)
    (H : Hierarchy V) (hc : ∀ A ∈ H, A = univ ∨ ∃ i, A = block c i)
    (T E : Finset (V × V)) : taggedScore T H E = score H E := by
  simp only [taggedScore, score, tags_on_blocks c H hc]

theorem tagged_compatible {W : Type*} [Fintype W] [LinearOrder W]
    (T E : Finset (W × W)) (hE : SimpleEdges E) (hn : 2 ≤ Fintype.card W) :
    ∀ e ∈ inputTriplets E, Tagged T (starTree (id : W → W)) e.1 e.2 := by
  intro e he
  apply (tags_on_blocks id (starTree (id : W → W)) (by simp [starTree]) T _ _).2
  exact (compatible_input E hE hn).2.2 e he

theorem tagged_two_optimum (T E : Finset (V × V)) (hn : 2 ≤ Fintype.card V) :
    OptimumAt T E 2 (cutOpt E 2) := by
  have upper (H : Hierarchy V) (hH : IsTree H) (h : H.card = 2) :
      taggedScore T H E ≤ cutOpt E 2 := by
    obtain ⟨c,hc⟩ := tagged_two_extract T E H hH h
    exact hc.trans (cutScore_le_opt E c)
  refine ⟨upper, ?_⟩
  obtain ⟨c, hc⟩ := cutOpt_achieved E (by decide : 0 < 2)
  obtain ⟨d, hd, hscore⟩ := exists_surjective_cut E c (by simpa using hn)
  obtain ⟨tree,card⟩ := twoTree_valid d hd
  refine ⟨twoTree d,tree,card,le_antisymm (upper _ tree card) ?_⟩
  have covers : ∀ A ∈ twoTree d, A = univ ∨ ∃ i, A = block d i := by
    intro A h
    rcases mem_insert.mp h with rfl | h
    · exact Or.inl rfl
    exact Or.inr ⟨0, mem_singleton.mp h⟩
  rwa [tag_blocks_score d _ covers, twoTree_score, hc]

theorem tag_recolor (T : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H)
    (E : Finset (V × V)) (A B : Finset (Taxon V)) (hAB : A ≠ B) :
    taggedScore T H E ≤ cutScore E (recolorRoot H hH A) + cutScore E (recolorRoot H hH B) := by
  classical
  unfold taggedScore cutScore
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro uv _
  exact root_recolor_inequality univ A B (pairClade H hH uv.1)
    (pairClade H hH uv.2) hAB (Tagged T H uv.1 uv.2)
    (Tagged T H uv.2 uv.1) (tag_separates T H hH)
    (tag_separates T H hH)

/-- Extract a cut from every legal tree, including trees that split private pairs. -/
theorem tagged_many_extract (T : Finset (V × V)) (H : Hierarchy V) (hH : IsTree H) {k : ℕ}
    (hk : 2 ≤ k) (hcard : H.card = k + 1) (E : Finset (V × V)) :
    ∃ c : V → Fin k, taggedScore T H E ≤ 2 * cutScore E c := by
  classical
  have hpalette : (H.erase univ).card = k := by
    rw [card_erase_of_mem hH.1, hcard]
    omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp
    (show 1 < (H.erase univ).card by omega)
  have hb := tag_recolor T H hH E A B hAB
  obtain ⟨ca, hca⟩ := encode_colors E (H.erase univ) hpalette
    (recolorRoot H hH A) (recolorRoot_mem H hH hA)
  obtain ⟨cb, hcb⟩ := encode_colors E (H.erase univ) hpalette
    (recolorRoot H hH B) (recolorRoot_mem H hH hB)
  rw [← hca, ← hcb] at hb
  by_cases h : cutScore E ca ≤ cutScore E cb
  · exact ⟨cb, by omega⟩
  · exact ⟨ca, by omega⟩

theorem tagged_many_optimum (T E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) : OptimumAt T E (k + 1) (2 * cutOpt E k) := by
  have upper (H : Hierarchy V) (hH : IsTree H) (h : H.card = k + 1) :
      taggedScore T H E ≤ 2 * cutOpt E k := by
    obtain ⟨c,hc⟩ := tagged_many_extract T H hH hk h E
    exact hc.trans (Nat.mul_le_mul_left 2 (cutScore_le_opt E c))
  refine ⟨upper, ?_⟩
  obtain ⟨c,hc⟩ := cutOpt_achieved E (show 0 < k by omega)
  obtain ⟨d,hd,hscore⟩ := exists_surjective_cut E c (by simpa using hn)
  have tree := starTree_valid d hd (by simpa using hk)
  have card : (starTree d).card = k + 1 := by simpa using starTree_card d hd (by simpa using hk)
  refine ⟨starTree d, tree, card, le_antisymm (upper _ tree card) ?_⟩
  rw [tag_blocks_score d _ (by simp [starTree]), starTree_score, hc]
  exact Nat.mul_le_mul_left 2 hscore

end CompatibleCuts
