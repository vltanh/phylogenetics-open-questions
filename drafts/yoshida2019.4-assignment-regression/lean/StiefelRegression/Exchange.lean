import StiefelRegression.Defs

/-! The only combinatorial ingredient: swapping an alternating reachable
set of rows preserves both injections and the total assignment weight. -/

namespace StiefelRegression

open Finset

variable {R C : Type*} [Fintype R] [Fintype C]

private def Reach (f g : Matching R C) (i₀ i : R) : Prop :=
  Relation.ReflTransGen (fun a b => f a = g b) i₀ i

private theorem reach_step (f g : Matching R C) {i₀ i k : R}
    (hi : Reach f g i₀ i) (h : f i = g k) : Reach f g i₀ k :=
  hi.tail h

private theorem reach_predecessor (f g : Matching R C) {i₀ i : R}
    (hi : Reach f g i₀ i) : i = i₀ ∨ ∃ k, Reach f g i₀ k ∧ f k = g i :=
  hi.cases_tail

/-- Switch the component beginning at the column used by g at i₀ and
unused by f.  The total weight is conserved for every real weight matrix. -/
theorem alternating_switch (w : R → C → ℝ) (f g : Matching R C)
    (i₀ : R) (hnot : ¬ Uses f (g i₀)) :
    ∃ f' g' : Matching R C,
      Within f f' (g i₀) ∧ Uses f' (g i₀) ∧
        weight w f' + weight w g' = weight w f + weight w g := by
  classical
  let S : R → Prop := Reach f g i₀
  have hs₀ : S i₀ := Relation.ReflTransGen.refl
  have forward {i k : R} (hi : S i) (h : f i = g k) : S k :=
    reach_step f g hi h
  have backward {i k : R} (hi : S i) (h : g i = f k) : S k := by
    rcases reach_predecessor f g hi with heq | ⟨p, hp, heq⟩
    · subst i
      exact False.elim (hnot ⟨k, h.symm⟩)
    · have hpk : p = k := f.injective (heq.trans h)
      simpa [hpk] using hp
  let f' : Matching R C :=
    ⟨fun i => if S i then g i else f i, by
      intro i k h
      by_cases hi : S i <;> by_cases hk : S k
      · exact g.injective (by simpa [hi, hk] using h)
      · have h' : g i = f k := by simpa [hi, hk] using h
        exact False.elim (hk (backward hi h'))
      · have h' : g k = f i := by simpa [hi, hk] using h.symm
        exact False.elim (hi (backward hk h'))
      · exact f.injective (by simpa [hi, hk] using h)⟩
  let g' : Matching R C :=
    ⟨fun i => if S i then f i else g i, by
      intro i k h
      by_cases hi : S i <;> by_cases hk : S k
      · exact f.injective (by simpa [hi, hk] using h)
      · have h' : f i = g k := by simpa [hi, hk] using h
        exact False.elim (hk (forward hi h'))
      · have h' : f k = g i := by simpa [hi, hk] using h.symm
        exact False.elim (hi (forward hk h'))
      · exact g.injective (by simpa [hi, hk] using h)⟩
  refine ⟨f', g', ?_, ?_, ?_⟩
  · intro i
    by_cases hi : S i
    · rcases reach_predecessor f g hi with heq | ⟨p, hp, heq⟩
      · left
        change (if S i then g i else f i) = g i₀
        simpa only [if_pos hi] using congrArg g heq
      · right
        refine ⟨p, ?_⟩
        change f p = (if S i then g i else f i)
        simpa only [if_pos hi] using heq
    · right
      refine ⟨i, ?_⟩
      change f i = (if S i then g i else f i)
      simp [hi]
  · refine ⟨i₀, ?_⟩
    change (if S i₀ then g i₀ else f i₀) = g i₀
    simp [hs₀]
  · unfold weight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change w i (if S i then g i else f i) + w i (if S i then f i else g i) = _
    by_cases hsi : S i <;> simp [hsi, add_comm]

/-- Finite assignment maximizers exist; no LP theorem is used. -/
theorem exists_maximum [Nonempty (Matching R C)] (w : R → C → ℝ) :
    ∃ f, IsMaximum w f := by
  classical
  obtain ⟨f, hf, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Matching R C))
      (weight w) Finset.univ_nonempty
  exact ⟨f, fun g => hmax g (Finset.mem_univ g)⟩

/-- All finite max-plus Stiefel circuit conditions are exactly loop-freeness
of the maximum-weight assignment matroid.  Both directions are proved
from concrete embeddings. -/
theorem circuit_iff_loopFree [Nonempty (Matching R C)] (w : R → C → ℝ) :
    CircuitCondition w ↔ LoopFree w := by
  constructor
  · intro hc j
    obtain ⟨f, hf⟩ := exists_maximum w
    by_cases hj : Uses f j
    · exact ⟨f, hj, hf⟩
    · obtain ⟨g, hwithin, huses, hge⟩ := hc f j hj (fun h _ => hf h)
      exact ⟨g, huses, fun h => (hf h).trans hge⟩
  · intro hl f j hj hlocal
    obtain ⟨g, ⟨i₀, hi₀⟩, hg⟩ := hl j
    obtain ⟨f', g', hwithin, huses, hsum⟩ :=
      alternating_switch w f g i₀ (by simpa [hi₀] using hj)
    refine ⟨f', ?_, ?_, ?_⟩
    · simpa [hi₀] using hwithin
    · simpa [hi₀] using huses
    · have hle := hg g'
      linarith

end StiefelRegression
