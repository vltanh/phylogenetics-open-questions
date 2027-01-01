module

public import LikelihoodMST.Pair
public import LikelihoodMST.Tour

@[expose] public noncomputable section

namespace LikelihoodMST

theorem broken_tour {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (order : Fin m ≃ I) (j : Fin m) :
    Links id id ((Finset.univ.erase j).image (around order)) (Finset.univ : Finset I) := by
  sorry

theorem spanning_bound {I E F A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m r k : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (hk : 0 < k)
    (hrA : r = Fintype.card A) (hkJ : k = Fintype.card J)
    (order : Fin m ≃ I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} (.join (.here i) u)).card ≤ 2)
    (hpair : ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff r ∧ (mismatches X g ≠ 0 → 0 < p) ∧
      loss K X {g.1, g.2} (.join (.here i) u) = pairCost r k (mismatches X g) p)
    (W : I × I → ℝ) (hw : ∀ g, W g = weight r k (mismatches X g))
    (D : Finset (I × I)) (hlinks : Links id id D (Finset.univ : Finset I))
    (hmin : ∀ H : Finset (I × I), Links id id H (Finset.univ : Finset I) →
        (∑ g ∈ D, W g) ≤ ∑ g ∈ H, W g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (hobs : observations t' = (Finset.univ : Finset I).val) (hbal : Balanced K')
    (hlift : ∀ j, mass K' (X j) Finset.univ t' = ∏ g ∈ D, fittedEntry r k X g j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links id id D (Finset.univ : Finset I) ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  sorry

end LikelihoodMST
