import StochasticConsensus.Defs

namespace StochasticConsensus
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem empirical_nonneg {I : Type*} [Fintype I]
    (w : I → ℝ) (profile : I → S) (hw : ∀ i, 0 ≤ w i) (x : S) :
    0 ≤ empirical w profile x := by
  unfold empirical
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : profile i = x
  · simpa [h] using hw i
  · simp [h]

theorem empirical_total {I : Type*} [Fintype I]
    (w : I → ℝ) (profile : I → S) :
    (∑ x, empirical w profile x) = ∑ i, w i := by
  classical
  unfold empirical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [eq_comm]

theorem empirical_unanimous {I : Type*} [Fintype I]
    (w : I → ℝ) (profile : I → S) (hs : ∑ i, w i = 1)
    (x : S) (hx : ∀ i, profile i = x) : empirical w profile = point x := by
  ext z
  by_cases h : x = z
  · subst z
    simp [empirical, point, hx, hs]
  · have h' : z ≠ x := Ne.symm h
    simp [empirical, point, hx, h, h']

theorem empirical_reindex {I : Type*} [Fintype I]
    (w : I → ℝ) (profile : I → S) (e : Equiv I I) :
    empirical (w ∘ e) (profile ∘ e) = empirical w profile := by
  ext x
  exact e.sum_comp (fun i => if profile i = x then w i else 0)

theorem empirical_push {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]
    (w : I → ℝ) (profile : I → S) (f : S → T) :
    push f (empirical w profile) = empirical w (f ∘ profile) := by
  classical
  ext t
  unfold push empirical
  change (∑ s, if f s = t then (∑ i, if profile i = s then w i else 0) else 0) =
    ∑ i, if f (profile i) = t then w i else 0
  calc
    (∑ s, if f s = t then (∑ i, if profile i = s then w i else 0) else 0) =
        ∑ s, ∑ i, if f s = t then (if profile i = s then w i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : f s = t <;> simp [h]
    _ = ∑ i, ∑ s, if f s = t then (if profile i = s then w i else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ i, if f (profile i) = t then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (profile i)]
      · simp
      · intro s hs hne
        have hne' : profile i ≠ s := Ne.symm hne
        simp [hne']
      · simp

theorem empirical_pareto {I F : Type*} [Fintype I]
    (w : I → ℝ) (profile : I → S) (feature : S → Set F)
    (a : F) (ha : ∀ i, a ∈ feature (profile i))
    (z : S) (hz : 0 < empirical w profile z) : a ∈ feature z := by
  classical
  have hex : ∃ i, profile i = z := by
    by_contra hn
    push_neg at hn
    have he : empirical w profile z = 0 := by simp [empirical, hn]
    linarith
  obtain ⟨i, hi⟩ := hex
  simpa [hi] using ha i

theorem mass_aware_assoc (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (p q r : S → ℝ) :
    mix (a + b) (mix a p b q) c r = mix a p (b + c) (mix b q c r) := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hbc : b + c ≠ 0 := ne_of_gt (add_pos hb hc)
  have habc : a + b + c ≠ 0 := ne_of_gt (add_pos (add_pos ha hb) hc)
  have habc' : a + (b + c) ≠ 0 := by simpa [add_assoc] using habc
  ext x
  unfold mix
  field_simp [hab, hbc, habc, habc']
  <;> ring

end
end StochasticConsensus
