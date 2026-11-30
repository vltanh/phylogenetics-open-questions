import SDMGauges.Kernel

namespace SDMGauges

open scoped BigOperators

theorem complete_pair_coverage {r : ℕ} (hr : 0 < r) (a b : Taxon r) :
    ∃ g : Gene r, inPanel g a ∧ inPanel g b := by
  rcases a with ⟨p, i⟩ | z <;> rcases b with ⟨q, j⟩ | w
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨some p, rfl, trivial⟩
  · exact ⟨some q, trivial, rfl⟩
  · exact ⟨some ⟨0, hr⟩, trivial, trivial⟩

theorem taxon_count (r : ℕ) : Fintype.card (Taxon r) = 4 * r + 2 := by
  simp [Taxon, Nat.mul_comm]

theorem gene_count (r : ℕ) : Fintype.card (Gene r) = r + 1 := by
  simp [Gene]

theorem weighted_variance_zero_iff {α : Type*} [Fintype α]
    (w z : α → ℝ) (hw : ∀ i, 0 < w i) (hW : (∑ i, w i) ≠ 0) :
    weightedVariance w z = 0 ↔ ∀ i j, z i = z j := by
  classical
  constructor
  · intro hv
    have hi (i : α) : z i = weightedMean w z := by
      have ht : w i * (z i - weightedMean w z) ^ 2 = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (le_of_lt (hw j)) (sq_nonneg _))).mp hv i
            (Finset.mem_univ i)
      by_contra hn
      have hp := mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      linarith
    intro i j
    exact (hi i).trans (hi j).symm
  · intro he
    have hm (i : α) : weightedMean w z = z i := by
      have hs : (∑ j, w j * z j) = (∑ j, w j) * z i := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [he j i]
      dsimp [weightedMean]
      rw [hs]
      exact mul_div_cancel_left₀ _ hW
    unfold weightedVariance
    apply Finset.sum_eq_zero
    intro i _
    rw [hm i]
    ring

theorem weighted_mean_constant {α : Type*} [Fintype α]
    (w z : α → ℝ) (c : ℝ) (hW : (∑ i, w i) ≠ 0)
    (hz : ∀ i, z i = c) : weightedMean w z = c := by
  dsimp [weightedMean]
  simp_rw [hz]
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hW

/- This connects the source deformations to the complete matrix, rather than
postulating a perturbation as the outcome of SDM. -/
theorem deformed_gauge_output {r : ℕ} (D : Taxon r → Taxon r → ℝ)
    (θ : Rates r) (hθ : PositiveRates θ) (t : Fin r → ℝ)
    (g : Gene r) (a b : Taxon r) (ha : inPanel g a) (hb : inPanel g b)
    (hab : a ≠ b) :
    deformed D θ (gauge θ t) g a b = perturbed D (scale θ) t a b := by
  have hh : scale θ / θ.hub * θ.hub = scale θ :=
    div_mul_cancel₀ _ (ne_of_gt hθ.1)
  have hp (p : Fin r) : scale θ / θ.spoke p * θ.spoke p = scale θ :=
    div_mul_cancel₀ _ (ne_of_gt (hθ.2 p))
  cases g with
  | none =>
      rcases a with ⟨p, i⟩ | z <;> rcases b with ⟨q, j⟩ | w
      · simp only [deformed, gauge, factor, geneRate, offset, perturbed,
          ← mul_assoc, hh, add_zero]
      · exact False.elim hb
      · exact False.elim ha
      · exact False.elim ha
  | some p =>
      rcases a with ⟨q, i⟩ | z <;> rcases b with ⟨v, j⟩ | w
      · dsimp [inPanel] at ha hb
        subst q
        subst v
        simp only [deformed, gauge, factor, geneRate, offset, perturbed,
          ← mul_assoc, hp, add_zero]
      · dsimp [inPanel] at ha
        subst q
        simp only [deformed, gauge, factor, geneRate, offset, perturbed,
          ← mul_assoc, hp, add_zero, zero_add]
      · dsimp [inPanel] at hb
        subst v
        simp only [deformed, gauge, factor, geneRate, offset, perturbed,
          ← mul_assoc, hp, add_zero, zero_add]
      · fin_cases z <;> fin_cases w
        · exact False.elim (hab rfl)
        · dsimp [deformed, gauge, factor, geneRate, offset, perturbed]
          norm_num
          rw [← mul_assoc, hp p]
        · dsimp [deformed, gauge, factor, geneRate, offset, perturbed]
          norm_num
          rw [← mul_assoc, hp p]
        · exact False.elim (hab rfl)

end SDMGauges
