import TkfComposition.Inverse
import TkfComposition.Jet

namespace TkfComposition

theorem scalar_fibres {M β c a b p q d e : ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : admissible M a p d) (hb : admissible M b q e) :
    observable M a β c p d = observable M b β c q e ↔
      p = q ∧ a = b ∧ (d = e ∨ silent M a p) := by
  constructor
  · intro ho
    have hm := congrArg Prod.fst ho
    have hk := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) ho
    have hv := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) ho
    change meanCount M a β c p d = meanCount M b β c q e at hm
    change crossLength M a β c p d = crossLength M b β c q e at hk
    change secondCount M a β c p d = secondCount M b β c q e at hv
    have hpq : p = q := by
      calc
        p = recoverComposition M β c (meanCount M a β c p d)
            (crossLength M a β c p d) := (composition_inverse hM hβ hc a p d).symm
        _ = recoverComposition M β c (meanCount M b β c q e)
            (crossLength M b β c q e) := by rw [hm, hk]
        _ = q := composition_inverse hM hβ hc b q e
    subst q
    have hdelta : contrastMean M a β c p d = contrastMean M b β c p e := by
      unfold contrastMean
      rw [hm]
    have hsquare : contrastSquare M a β c p d = contrastSquare M b β c p e := by
      unfold contrastSquare
      rw [hk, hv]
    by_cases hs : silent M a p
    · have hab : a = b := by
        rcases hs with ⟨hp, haz⟩ | ⟨hp, ham⟩
        · subst p
          subst a
          rw [mean_formula, mean_formula] at hm
          have hz : e * b = 0 := by simpa using hm.symm
          have hbz : b = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hb.2.2.2.2)
          exact hbz.symm
        · subst p
          subst a
          rw [mean_formula, mean_formula] at hm
          have hz : e * (b - M) = 0 := by nlinarith [hm]
          have hbM : b = M := sub_eq_zero.mp
            ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hb.2.2.2.2))
          exact hbM.symm
      exact ⟨rfl, hab, Or.inr hs⟩
    · have hS : 0 < contrastSquare M a β c p d := by
        have hnon := contrast_nonneg (β := β) (c := c) (p := p) (d := d) ha.1 ha.2.1
        by_contra hh
        have hz : contrastSquare M a β c p d = 0 :=
          le_antisymm (le_of_not_gt hh) hnon
        exact hs ((contrast_zero_iff hM ha).mp hz)
      have hA : 0 ≤ M * p * (1 - p) :=
        mul_nonneg (mul_nonneg (le_of_lt hM) ha.2.2.1) (sub_nonneg.mpr ha.2.2.2.1)
      have hq1 := contrast_quadratic M a β c p d
      have hq2 := contrast_quadratic M b β c p e
      rw [← hdelta, ← hsquare] at hq2
      have hde : d = e := positive_root_unique hA hS ha.2.2.2.2 hb.2.2.2.2 hq1 hq2
      have hab : a = b := by
        rw [contrast_mean_formula, contrast_mean_formula, ← hde] at hdelta
        have hz : d * (a - b) = 0 := by nlinarith [hdelta]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt ha.2.2.2.2))
      exact ⟨rfl, hab, Or.inl hde⟩
  · rintro ⟨rfl, rfl, hde | hs⟩
    · rw [hde]
    · rcases hs with ⟨hp, ha0⟩ | ⟨hp, haM⟩
      · rw [hp, ha0, (silent_observable M β c d).1, (silent_observable M β c e).1]
      · rw [hp, haM, (silent_observable M β c d).2, (silent_observable M β c e).2]

theorem alphabet_fibres {α : Type*} {M β c d e : ℝ} {p q a b : α → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : ∀ i, admissible M (a i) (p i) d)
    (hb : ∀ i, admissible M (b i) (q i) e) :
    (∀ i, observable M (a i) β c (p i) d = observable M (b i) β c (q i) e) ↔
      p = q ∧ a = b ∧ (d = e ∨ ∀ i, silent M (a i) (p i)) := by
  constructor
  · intro ho
    have hf := fun i => (scalar_fibres hM hβ hc (ha i) (hb i)).mp (ho i)
    refine ⟨funext (fun i => (hf i).1), funext (fun i => (hf i).2.1), ?_⟩
    by_cases heq : d = e
    · exact Or.inl heq
    · exact Or.inr (fun i => (hf i).2.2.resolve_left heq)
  · rintro ⟨rfl, rfl, heq | hs⟩ i
    · exact (scalar_fibres hM hβ hc (ha i) (hb i)).mpr ⟨rfl, rfl, Or.inl heq⟩
    · exact (scalar_fibres hM hβ hc (ha i) (hb i)).mpr ⟨rfl, rfl, Or.inr (hs i)⟩

theorem substitution_inverse (μt νt : ℝ) :
    -Real.log (Real.exp (-(μt + νt))) - μt = νt := by
  rw [Real.log_exp]
  ring

theorem no_insertion_collision (M : ℕ) (β s w : ℝ) :
    projectedPgf 0 M β 0 (1 / 2) (β / 2) s w =
      projectedPgf 0 M β 0 (1 / 3) (β / 4) s w := by
  have hu : slopeZero β 0 (1 / 2) (β / 2) =
      slopeZero β 0 (1 / 3) (β / 4) := by unfold slopeZero h; ring
  unfold projectedPgf
  rw [hu]
  simp [denominator]

theorem first_moment_collision (M β c : ℝ) :
    meanCount M 0 β c (1 / 2) (β / 4) =
      meanCount M 0 β c (3 / 7) (β / 8) := by
  rw [mean_formula, mean_formula]
  ring

theorem silent_pgf (M : ℕ) (β c d e s w : ℝ) :
    projectedPgf 0 M β c 0 d s w = projectedPgf 0 M β c 0 e s w ∧
    projectedPgf M 0 β c 1 d s w = projectedPgf M 0 β c 1 e s w := by
  simp [projectedPgf, slopeOne, slopeZero]

theorem silent_family_pgf (β c d e r : ℝ) :
    familyPgf β c d r r = familyPgf β c e r r := by
  simp [familyPgf]

theorem empty_pgf (β c p d s w : ℝ) : projectedPgf 0 0 β c p d s w = 1 := by
  simp [projectedPgf]

end TkfComposition
