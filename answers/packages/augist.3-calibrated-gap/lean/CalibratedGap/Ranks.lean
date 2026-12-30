module

public import CalibratedGap.Level
public import CalibratedGap.RankDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω : Type} [Fintype Ω] {M : ℕ}

omit [Fintype Ω] in
lemma rank_as_tail (T : Ω → ℝ) (w : Fin (M+1) → Ω) (i : Fin (M+1)) :
    scoreRank T w i = tail (uniform (Fin (M+1))) (T ∘ w) (T (w i)) := by
  unfold scoreRank tail uniform
  rw [sum_div]
  simp [ite_div]

omit [Fintype Ω] in
lemma rankSwap (T : Ω → ℝ) (w : Fin (M+1) → Ω) (i : Fin (M+1)) :
    scoreRank T (w ∘ Equiv.swap 0 i) 0 = scoreRank T w i := by
  simp only [scoreRank, Function.comp_apply, Equiv.swap_apply_left]
  exact congrArg (fun x : ℝ => x / (M+1:ℝ))
    (Equiv.sum_comp (Equiv.swap 0 i) (fun j => if T (w i) ≤ T (w j) then (1:ℝ) else 0))

/-- `thm:ranks` Exchangeable scores give a valid inclusive rank even in the presence of ties. -/
theorem exchangeableLevel (μ : (Fin (M+1) → Ω) → ℝ)
    (hμ : Law μ) (T : Ω → ℝ)
    (hs : ∀ w i, μ (w ∘ Equiv.swap 0 i) = μ w)
    (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (∑ w, if scoreRank T w 0 ≤ α then μ w else 0) ≤ α := by
  let p := uniform (Fin (M+1))
  have hp : Law p := lawUniform (by simp)
  let hit (w : Fin (M+1) → Ω) (i : Fin (M+1)) := if scoreRank T w i ≤ α then (1:ℝ) else 0
  have he (w : Fin (M+1) → Ω) : (∑ i, p i * hit w i) ≤ α := by
    simp only [hit, mul_ite, mul_one, mul_zero]
    exact composite_null_level p (T ∘ w) (scoreRank T w) hp.1 hp.2
      (fun i => (rank_as_tail T w i).symm.le) α hα
  have hswap (i : Fin (M+1)) : (∑ w, μ w * hit w i) = ∑ w, μ w * hit w 0 := by
    apply Fintype.sum_equiv ((Equiv.swap 0 i).arrowCongr (Equiv.refl Ω))
    intro w
    change μ w * hit w i = μ (w ∘ Equiv.swap 0 i) * hit (w ∘ Equiv.swap 0 i) 0
    rw [hs]
    simp only [hit, rankSwap]
  calc
    _ = ∑ w, μ w * hit w 0 := by simp [hit]
    _ = ∑ i, p i * ∑ w, μ w * hit w i := by
      simp only [hswap, ← sum_mul, hp.2, one_mul]
    _ = ∑ w, μ w * ∑ i, p i * hit w i := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ w, μ w * α := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (he w) (hμ.1 w)
    _ = _ := by rw [← sum_mul,hμ.2,one_mul]

omit [Fintype Ω] in
lemma rankedCons (T : Ω → ℝ) (w : Ω) (rep : Fin M → Ω) :
    scoreRank T (Fin.consEquiv (fun _ : Fin (M+1) => Ω) (w,rep)) 0 = rankedP T w rep := by
  change scoreRank T (Fin.cons w rep) 0 = _
  rw [scoreRank, Fin.sum_univ_succ]
  simp [rankedP]

lemma uniformRanks (T : Ω → ℝ) (hn : 0 < Fintype.card Ω)
    (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (∑ rep : Fin M → Ω, ∑ w, if rankedP T w rep ≤ α then uniform Ω w else 0) /
      (Fintype.card (Fin M → Ω) : ℝ) ≤ α := by
  let e := Fin.consEquiv (fun _ : Fin (M+1) => Ω)
  have h : Fintype.card (Fin (M+1) → Ω) = Fintype.card Ω * Fintype.card (Fin M → Ω) :=
    (Fintype.card_congr e.symm).trans (Fintype.card_prod _ _)
  have pos : 0 < Fintype.card (Fin (M+1) → Ω) := by
    rw [h, Fintype.card_fun]
    positivity
  have he := exchangeableLevel _ (lawUniform pos) T (fun _ _ => rfl) α hα
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm] at he
  simp only [uniform, e, rankedCons, h, Nat.cast_mul] at he
  simp only [uniform, sum_div, ite_div, zero_div]
  simpa only [mul_inv, div_eq_mul_inv] using he

/-- `thm:perm` Independent whole-bank reference draws give a conservative Monte Carlo test. -/
theorem monte_carlo_permutation_level {L M : ℕ} (b : Fin L → Row)
    (hM : 0 < M) (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ rep : Fin M → Ref b,
       ∑ w : Ref b, if monteCarloP T w rep ≤ α then nullLaw x f w else 0) /
        (Fintype.card (Fin M → Ref b) : ℝ) ≤ α := by
  have _ := hM
  have step (rep : Fin M → Ref b) :
      (∑ w : Ref b, if monteCarloP T w rep ≤ α then nullLaw x f w else 0) ≤
      ∑ w : Ref b, if monteCarloP T w rep ≤ α then uniform (Ref b) w else 0 := by
    apply dominatingEvent _ _ _ hx hf
    intro y z h hy
    apply le_trans _ hy
    unfold monteCarloP
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply add_le_add_right
    exact sum_le_sum fun m _ => indicatorLe fun e => (hT _ _ h).trans e
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun r _ => step r) (by positivity))
  exact uniformRanks (T ∘ refBanks) (refPos b) α hα

end CalibratedGap
