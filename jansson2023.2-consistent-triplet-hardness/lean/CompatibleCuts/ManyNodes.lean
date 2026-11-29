import CompatibleCuts.Hierarchy
import CompatibleCuts.ColorRefinement

namespace CompatibleCuts

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The elementary two-color averaging step, written without probability. -/
theorem root_recolor_inequality {C : Type*} [DecidableEq C]
    (root a b x y : C) (hab : a ≠ b) (P Q : Prop)
    (hP : P → x ≠ root ∧ x ≠ y) (hQ : Q → y ≠ root ∧ y ≠ x) :
    indicator P + indicator Q ≤
      indicator ((if x = root then a else x) ≠ (if y = root then a else y)) +
      indicator ((if x = root then b else x) ≠ (if y = root then b else y)) := by
  classical
  by_cases hx : x = root
  · have hnotP : ¬P := fun h => (hP h).1 hx
    by_cases hy : y = root
    · have hnotQ : ¬Q := fun h => (hQ h).1 hy
      simp [indicator, hx, hy, hnotP, hnotQ]
    · by_cases hay : a = y
      · have hby : b ≠ y := fun h => hab (hay.trans h.symm)
        by_cases hq : Q <;> simp [indicator, hx, hy, hnotP, hay, hby, hq] <;> omega
      · by_cases hq : Q <;> simp [indicator, hx, hy, hnotP, hay, hq] <;> omega
  · by_cases hy : y = root
    · have hnotQ : ¬Q := fun h => (hQ h).1 hy
      by_cases hxa : x = a
      · have hxb : x ≠ b := fun h => hab (hxa.symm.trans h)
        by_cases hp : P <;> simp [indicator, hx, hy, hnotQ, hxa, hxb, hp] <;> omega
      · by_cases hp : P <;> simp [indicator, hx, hy, hnotQ, hxa, hp] <;> omega
    · by_cases hxy : x = y
      · have hnotP : ¬P := fun h => (hP h).2 hxy
        have hnotQ : ¬Q := fun h => (hQ h).2 hxy.symm
        simp [indicator, hx, hy, hxy, hnotP, hnotQ]
      · by_cases hp : P <;> by_cases hq : Q <;>
          simp [indicator, hx, hy, hxy, hp, hq]

noncomputable def recolorRoot (H : Hierarchy V) (hH : IsTree H)
    (A : Finset (Taxon V)) (v : V) : Finset (Taxon V) :=
  if pairClade H hH v = univ then A else pairClade H hH v

theorem recolorRoot_mem (H : Hierarchy V) (hH : IsTree H)
    {A : Finset (Taxon V)} (hA : A ∈ H.erase univ) (v : V) :
    recolorRoot H hH A v ∈ H.erase univ := by
  classical
  unfold recolorRoot
  split_ifs with hv
  · exact hA
  · exact mem_erase.mpr ⟨hv, (pairClade_spec H hH v).1⟩

theorem recolorRoot_score_bound (H : Hierarchy V) (hH : IsTree H)
    (E : Finset (V × V)) (A B : Finset (Taxon V)) (hAB : A ≠ B) :
    score H E ≤ cutScore E (recolorRoot H hH A) + cutScore E (recolorRoot H hH B) := by
  classical
  unfold score cutScore
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro uv _
  exact root_recolor_inequality univ A B (pairClade H hH uv.1)
    (pairClade H hH uv.2) hAB (PrivateDisplay H uv.1 uv.2)
    (PrivateDisplay H uv.2 uv.1) (displayed_pair_separates H hH)
    (displayed_pair_separates H hH)

/-- Extract a cut from every legal tree, including trees that split private pairs. -/
theorem many_node_extract (H : Hierarchy V) (hH : IsTree H) {k : ℕ}
    (hk : 2 ≤ k) (hcard : H.card = k + 1) (E : Finset (V × V)) :
    ∃ c : V → Fin k, score H E ≤ 2 * cutScore E c := by
  classical
  have hpalette : (H.erase univ).card = k := by
    rw [card_erase_of_mem hH.1, hcard]
    omega
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp
    (show 1 < (H.erase univ).card by omega)
  have hb := recolorRoot_score_bound H hH E A B hAB
  obtain ⟨ca, hca⟩ := encode_colors E (H.erase univ) hpalette
    (recolorRoot H hH A) (recolorRoot_mem H hH hA)
  obtain ⟨cb, hcb⟩ := encode_colors E (H.erase univ) hpalette
    (recolorRoot H hH B) (recolorRoot_mem H hH hB)
  rw [← hca, ← hcb] at hb
  by_cases h : cutScore E ca ≤ cutScore E cb
  · exact ⟨cb, by omega⟩
  · exact ⟨ca, by omega⟩

/-- Split unused colors first, so the constructed tree has exactly `k+1` nodes. -/
theorem many_node_construct (E : Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hn : k ≤ Fintype.card V) (c : V → Fin k) :
    ∃ H : Hierarchy V, IsTree H ∧ H.card = k + 1 ∧
      2 * cutScore E c ≤ score H E := by
  obtain ⟨d, hd, hscore⟩ := exists_surjective_cut E c (by simpa using hn)
  refine ⟨starTree d, starTree_valid d hd (by simpa using hk),
    by simpa using starTree_card d hd (by simpa using hk), ?_⟩
  rw [starTree_score]
  exact Nat.mul_le_mul_left 2 hscore

end CompatibleCuts
