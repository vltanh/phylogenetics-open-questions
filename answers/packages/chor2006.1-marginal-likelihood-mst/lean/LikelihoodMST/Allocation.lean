module

public import LikelihoodMST.Mixture

@[expose] public noncomputable section

namespace LikelihoodMST

theorem column_allocation {I E A : Type} [Fintype I] [Fintype E] [Fintype A]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (x : I → A) (i : I) (u : Tree I E)
    (h : 0 < mass K x Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, (∀ s, 0 < mass K x s (.join (.here i) u)) ∧
      Allocated (.join (.here i) u) (fun s => -Real.log (mass K x s (.join (.here i) u))) w := by
  sorry

theorem allocate {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u) (fun s => loss K X s (.join (.here i) u)) w := by
  sorry

theorem counted_allocation {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u)) (n : J → ℕ) :
    ∃ w : E → ℝ, Allocated (.join (.here i) u)
      (fun s => ∑ j, (n j : ℝ) * -Real.log (mass K (X j) s (.join (.here i) u))) w := by
  sorry

end LikelihoodMST
