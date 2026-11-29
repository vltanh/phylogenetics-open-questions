import EssentialMedian.Defs
namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

lemma pair_le_dist (x y : E → ℝ) (e f : E) :
    (x e - y e) - (x f - y f) ≤ tropicalDist x y := by
  unfold tropicalDist
  exact sub_le_sub (Finset.le_sup' _ (Finset.mem_univ e))
    (Finset.inf'_le _ (Finset.mem_univ f))

lemma dist_nonneg (x y : E → ℝ) : 0 ≤ tropicalDist x y := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have h := pair_le_dist x y e e
  simpa using h

lemma dist_le (x y : E → ℝ) (a b : ℝ)
    (ha : ∀ e, a ≤ x e - y e) (hb : ∀ e, x e - y e ≤ b) :
    tropicalDist x y ≤ b - a := by
  unfold tropicalDist
  exact sub_le_sub (Finset.sup'_le _ _ (by simpa using hb))
    (Finset.le_inf' _ _ (by simpa using ha))

lemma dist_self (x : E → ℝ) : tropicalDist x x = 0 := by
  apply le_antisymm
  · simpa using dist_le x x 0 0 (by simp) (by simp)
  · exact dist_nonneg x x

lemma dist_zero_iff (x y : E → ℝ) : tropicalDist x y = 0 ↔ ProjectivelyEqual x y := by
  constructor
  · intro h
    obtain ⟨e⟩ := ‹Nonempty E›
    refine ⟨x e - y e, ?_⟩
    intro f
    have h₁ := pair_le_dist x y f e
    have h₂ := pair_le_dist x y e f
    rw [h] at h₁ h₂
    linarith
  · rintro ⟨c, h⟩
    apply le_antisymm
    · have hb := dist_le x y c c (by intro e; rw [h e]; linarith)
        (by intro e; rw [h e]; linarith)
      simpa using hb
    · exact dist_nonneg x y

lemma block_pair_lower (u x : E → ℝ) (label : E → I) (ε : ℝ)
    {i j : I} {e f : E} (he : label e = i) (hf : label f = j) (hij : i ≠ j) :
    ε + (x e - u e) - (x f - u f) ≤ tropicalDist x (blockSample u label ε i) := by
  have h := pair_le_dist x (blockSample u label ε i) e f
  simp only [blockSample, he, hf, if_pos rfl, if_neg (Ne.symm hij)] at h
  linarith

lemma exists_third (hcard : 3 ≤ Fintype.card I) (i j : I) :
    ∃ t : I, t ≠ i ∧ t ≠ j := by
  by_contra! h
  have hsub : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : t = i
    · exact Or.inl hi
    · exact Or.inr (h t hi)
  have hc := Finset.card_le_card hsub
  have hc₂ : ({i,j} : Finset I).card ≤ 2 := by
    have h := Finset.card_insert_le i ({j} : Finset I)
    simpa using h
  simp only [Finset.card_univ] at hc
  omega

lemma center_distance (u : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    (hcard : 3 ≤ Fintype.card I) {ε : ℝ} (hε : 0 ≤ ε) (i : I) :
    tropicalDist u (blockSample u label ε i) = ε := by
  obtain ⟨j, hji, _⟩ := exists_third hcard i i
  obtain ⟨e, he⟩ := hs i
  obtain ⟨f, hf⟩ := hs j
  apply le_antisymm
  · have h := dist_le u (blockSample u label ε i) 0 ε
        (by intro e; by_cases h : label e = i <;> simp [blockSample, h, hε])
        (by intro e; by_cases h : label e = i <;> simp [blockSample, h, hε])
    simpa using h
  · have h := block_pair_lower u u label ε he hf (Ne.symm hji)
    simpa using h

end EssentialMedian
