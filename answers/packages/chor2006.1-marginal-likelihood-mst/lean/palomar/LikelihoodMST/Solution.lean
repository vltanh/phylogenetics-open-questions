import LikelihoodMST.Results

open LikelihoodMST
open scoped BigOperators

namespace LikelihoodMSTChallenge

theorem read_two {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i, (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1)
    (E : J → (∀ i, Ω i) → Bool) (S : J → Finset ι)
    (hE : ∀ j x y, (∀ i ∈ S j, x i = y i) → E j x = E j y)
    (hS : ∀ i, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) :
    (eventMass w (fun x => decide (∀ j, E j x = true)))^2 ≤ ∏ j, eventMass w (E j) := by
  exact LikelihoodMST.read_two w hw E S hE hS

theorem cyclic_loss_bound {m k : ℕ} (likelihood : Fin k → ℝ)
    (pairs : Fin m → Fin k → ℝ) (weights : Fin m → ℝ)
    (hl : ∀ j, 0 < likelihood j) (hp : ∀ i j, 0 < pairs i j)
    (hc : ∀ j, (likelihood j)^2 ≤ ∏ i, pairs i j)
    (hw : ∀ i, weights i ≤ ∑ j, -Real.log (pairs i j)) :
    (∑ i, weights i) ≤ 2 * ∑ j, -Real.log (likelihood j) := by
  exact LikelihoodMST.cyclic_loss_bound likelihood pairs weights hl hp hc hw

theorem drop_heaviest_factor {m : ℕ} (hm : 0 < m) (weights : Fin m → ℝ) :
    ∃ e : Fin m, (∑ i ∈ Finset.univ.erase e, weights i) ≤
      (1 - 1 / (m : ℝ)) * ∑ i, weights i := by
  exact LikelihoodMST.drop_heaviest_factor hm weights

theorem cyclic_likelihood_factor {m k : ℕ} (hm : 2 ≤ m) (likelihood : Fin k → ℝ)
    (pairs : Fin m → Fin k → ℝ) (weights : Fin m → ℝ)
    (chosenCost rootCost : ℝ) (hroot : 0 ≤ rootCost)
    (hl : ∀ j, 0 < likelihood j) (hp : ∀ i j, 0 < pairs i j)
    (hc : ∀ j, (likelihood j)^2 ≤ ∏ i, pairs i j)
    (hw : ∀ i, weights i ≤ ∑ j, -Real.log (pairs i j))
    (hpath : ∀ e, chosenCost ≤ ∑ i ∈ Finset.univ.erase e, weights i) :
    chosenCost ≤ factor m * (∑ j, -Real.log (likelihood j)) ∧
      chosenCost + rootCost ≤ factor m * ((∑ j, -Real.log (likelihood j)) + rootCost) := by
  exact LikelihoodMST.cyclic_likelihood_factor hm likelihood pairs weights chosenCost rootCost hroot hl hp hc hw hpath

theorem forced_internal_likelihood {m n r : ℕ}
    (T : Phylogeny m n) (p : Fin n → ℝ) (x : Fin m → Fin r) (assignment : Fin n → Fin r)
    (hleaf : ∀ i, assignment (T.leaf i) = x i)
    (hforced : ∀ y : Fin n → Fin r, (∀ i, y (T.leaf i) = x i) → y ≠ assignment →
      ∃ v, v ≠ T.tree.root ∧ p v = 0 ∧ y (T.tree.parent v) ≠ y v) :
    modifiedProbability T p x =
      ∏ v ∈ Finset.univ.erase T.tree.root,
        transition (p v) (assignment (T.tree.parent v)) (assignment v) := by
  exact LikelihoodMST.forced_internal_likelihood T p x assignment hleaf hforced

end LikelihoodMSTChallenge
