module
public import InheritanceQuartets.Defs
import all InheritanceQuartets.Defs
public noncomputable section

open InheritanceQuartets
open scoped BigOperators

namespace InheritanceQuartetsChallenge

/-- Averaging preserves the exchangeability equality of discordants. -/
theorem correlated_discordant_equality {I : Type*} [Fintype I]
    (weight : I → ℝ) (component : I → QuartetCF)
    (h : ∀ i, component i 1 = component i 2) :
    mix weight component 1 = mix weight component 2 := by
  simp only [mix, h]

/-- With a true displayed cut, common inheritance keeps strict support. -/
theorem common_inheritance_strict_order {I : Type*} [Fintype I]
    (weight : I → ℝ) (component : I → QuartetCF)
    (hpos : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hdom : ∀ i, component i 1 < component i 0)
    (hdis : ∀ i, component i 1 = component i 2) :
    mix weight component 1 = mix weight component 2 ∧
      mix weight component 1 < mix weight component 0 := by
  classical
  refine ⟨correlated_discordant_equality weight component hdis, ?_⟩
  have hp : ∃ i, 0 < weight i := by
    by_contra! h
    have hz (i : I) : weight i = 0 := le_antisymm (h i) (hpos i)
    simp [hz] at hsum
  obtain ⟨i, hi⟩ := hp
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hdom k).le (hpos k))
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hdom i) hi⟩

private theorem sign_free_coordinates (q : QuartetCF) (i : Fin 3)
    (hi : hasSignFreeSplit q i) : ∃ v : ℝ, q i ≠ v ∧ ∀ k, k ≠ i → q k = v := by
  obtain ⟨a, b, hab, hai, hbi, heq, hne⟩ := hi
  have cover : ∀ a b i : Fin 3, a ≠ b → a ≠ i → b ≠ i → ∀ k, k = i ∨ k = a ∨ k = b := by
    decide
  refine ⟨q a, hne, ?_⟩
  intro k hki
  rcases cover a b i hab hai hbi k with hk | hk | hk
  · exact (hki hk).elim
  · rw [hk]
  · rw [hk, ← heq]

/-- A nonuniform two-equal quartet identifies one cut split regardless of sign. -/
theorem sign_free_entry_is_unique (q : QuartetCF) (i j : Fin 3)
    (hi : hasSignFreeSplit q i) (hj : hasSignFreeSplit q j) : i = j := by
  by_contra h
  have remaining : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k, hki, hkj⟩ := remaining i j h
  obtain ⟨v, hne, hval⟩ := sign_free_coordinates q i hi
  obtain ⟨w, _, hval'⟩ := sign_free_coordinates q j hj
  exact hne ((hval' i h).trans ((hval' k hkj).symm.trans (hval k hki)))

/-- Positive-length example at each fixed correlation below one. -/
theorem explicit_anomalous_cut (rho : ℝ) (hlo : 0 ≤ rho) (hhi : rho < 1) :
    let x := 1 - (1-rho)/32
    0 < x ∧ x < 1 ∧ cherryCutCF rho x x < 1/3 - (1-rho)/24 := by
  let d := 1 - rho
  let e := d / 32
  have hd : 0 < d := sub_pos.mpr hhi
  have hdlim : d ≤ 1 := by dsimp [d]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have helim : e < 1 := by dsimp [e]; linarith
  change 0 < 1 - e ∧ 1 - e < 1 ∧ cherryCutCF rho (1 - e) (1 - e) < 1/3 - d/24
  refine ⟨sub_pos.mpr helim, by linarith, ?_⟩
  have hq : 0 ≤ (2/3 - d/3) * e^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hp : 0 < d * e / 4 := by positivity
  calc
    cherryCutCF rho (1 - e) (1 - e) =
        1/3 - d/24 - d*e/4 - (2/3 - d/3)*e^2 := by
      unfold cherryCutCF
      dsimp [e, d]
      ring
    _ < _ := by linarith

end InheritanceQuartetsChallenge
