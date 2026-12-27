module

public import ReticulationMoments.Tensor

public import ReticulationMoments.Finite

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

variable [Fintype R] [Fintype I] [DecidableEq R]

theorem adaptive_grid (model : Model R I X) (μ : Law R)
    (marginal : R → ProbabilityMeasure Probability) (indep : ProductMoments μ marginal) :
    ∃ (n : R → ℕ) (node : (r : R) → Fin (n r) → Probability)
      (w : (r : R) → Fin (n r) → ℝ),
      (∀ r, 0 < n r) ∧ (∀ r, n r ≤ atomCount model r) ∧
      (∀ r, Function.Injective (node r)) ∧ (∀ r j, 0 < w r j) ∧
      (∀ r, ∑ j, w r j = 1) ∧
      ∀ x, observedLaw model μ x =
        ∑ j : ((r : R) → Fin (n r)), (∏ r, w r (j r)) *
          observation model x (fun r => node r (j r)) := by
  classical
  choose n node w pos lim inj pw mass rule using
    fun r => univariate (marginal r) (degree model r / 2)
  refine ⟨n,node,w,pos,lim,inj,pw,mass,?_⟩
  apply forward model (expect_rule μ) (eval_rule (grid node) (joint w))
  intro a ha
  change moment μ a = _
  have claim (r) := rule r (a r) (by have := ha r; omega)
  rw [indep]
  simp_rw [claim]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,evalAt,monoTerm,joint,grid]

theorem grid_minimal [∀ i, Fintype (X i)] (model : Model R I X) (left : hasLeftInverse model)
    (n : R → ℕ) (node : (r : R) → Fin (n r) → Probability) (w : (r : R) → Fin (n r) → ℝ)
    (pos : ∀ r, 0 < n r) (lim : ∀ r, n r ≤ atomCount model r)
    (inj : ∀ r, Function.Injective (node r)) (pw : ∀ r i, 0 < w r i)
    {k : ℕ} (nodes : Fin k → Point R) (weight : Fin k → ℝ)
    (obs : ∀ x, (∑ j : ((r : R) → Fin (n r)), (∏ r, w r (j r)) *
          observation model x (fun r => node r (j r))) = finiteObservation model nodes weight x) :
    (∏ r, n r) ≤ k := by
  classical
  have h := inverse model left (eval_rule (grid node) (joint w)) (eval_rule nodes weight) obs
  have ha : Function.Injective (exponent (n := n)) := by
    intro i j e
    exact funext fun r => Fin.ext (congrFun e r)
  have good (i j : Choice n) : ∀ r, (exponent i + exponent j) r ≤ degree model r := by
    intro r
    have hi := (i r).isLt
    have hj := (j r).isLt
    have hl := lim r
    unfold atomCount at hl
    change (i r).val + (j r).val ≤ _
    omega
  have card := rank_test _ (eval_rule (grid node) (joint w)) exponent ha
    (grid_pd node pos inj w pw) nodes weight (fun i j => h _ (good i j))
  simpa [Choice,Fintype.card_pi] using card

end

end ReticulationMoments.Proof
