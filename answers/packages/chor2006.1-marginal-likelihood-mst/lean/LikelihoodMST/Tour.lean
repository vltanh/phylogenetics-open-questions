module

public import LikelihoodMST.Allocation

@[expose] public noncomputable section

namespace LikelihoodMST

theorem tour_bound {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m : ℕ) (hm : 2 ≤ m) (blocks : Fin m → Finset I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges (blocks z) (.join (.here i) u)).card ≤ 2)
    (c : Fin m → ℝ) (hc : ∀ z, c z ≤ loss K X (blocks z) (.join (.here i) u))
    (out root : ℝ) (hroot : 0 ≤ root)
    (hmin : ∀ j, out ≤ ∑ z ∈ Finset.univ.erase j, c z) :
    out ≤ factor m * loss K X Finset.univ (.join (.here i) u) ∧
    out + root ≤ factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  sorry

end LikelihoodMST
