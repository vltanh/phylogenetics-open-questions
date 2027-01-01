module

public import LikelihoodMST.Allocation

@[expose] public noncomputable section

namespace LikelihoodMST

theorem symmetric_pair {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A] (hr : 2 ≤ Fintype.card A)
    (θ : E → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (X : J → I → A) (i : I) (u : Tree I E)
    (ho : observations (.join (.here i) u) = (Finset.univ : Finset I).val)
    (h : ∀ j, 0 < mass (fun e => symmetric (θ e)) (X j) Finset.univ (.join (.here i) u)) :
    Balanced (fun e => symmetric (A := A) (θ e)) ∧
    ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff (Fintype.card A) ∧
      (mismatches X g ≠ 0 → 0 < p) ∧
      loss (fun e => symmetric (θ e)) X {g.1, g.2} (.join (.here i) u) =
        pairCost (Fintype.card A) (Fintype.card J) (mismatches X g) p := by
  sorry

end LikelihoodMST
