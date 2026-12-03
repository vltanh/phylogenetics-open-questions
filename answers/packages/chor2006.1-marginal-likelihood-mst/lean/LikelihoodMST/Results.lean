module

public import LikelihoodMST.Model

@[expose] public section

namespace LikelihoodMST

open scoped BigOperators
open Filter

-- BEGIN FINNER TARGET
/-- Lemma 1, the product-space inequality for events with read load at most two. -/
theorem read_two {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i, (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1)
    (E : J → (∀ i, Ω i) → Bool) (S : J → Finset ι)
    (hE : ∀ j x y, (∀ i ∈ S j, x i = y i) → E j x = E j y)
    (hS : ∀ i, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) :
    (eventMass w (fun x => decide (∀ j, E j x = true)))^2 ≤ ∏ j, eventMass w (E j) := by
-- END FINNER TARGET
  -- Apply Cauchy--Schwarz in each coordinate and retain the old incidence bound.
  sorry

-- BEGIN CYCLE TARGET
/-- The comparator's cyclic consecutive-leaf likelihood bound. -/
theorem cyclic_probability {m n r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (T : Phylogeny m n) (p : Fin n → ℝ) (hT : T.valid) (hp : allowed r T.tree p) :
    ∃ (order : Fin m ≃ Fin m) (q : Fin m → ℝ),
      (∀ i, 0 ≤ q i ∧ q i ≤ cutoff r) ∧
      ∀ x : Fin m → Fin r, (modifiedProbability T p x)^2 ≤
        ∏ i : Fin m, transition (q i) (x (order i)) (x (order (nextIndex i))) := by
-- END CYCLE TARGET
  -- Root at a leaf, use independent increments, and choose a contour leaf order.
  sorry

-- BEGIN APPROX TARGET
/-- Theorem 2, including existence of a valid likelihood-preserving binary lift. -/
theorem entropy_mst_approximation {m k r : ℕ} (hm : 2 ≤ m) (hk : 0 < k) (hr : 2 ≤ r)
    (A : Alignment m k r) (G : Spanning m) (hG : isMinimum A G) :
    ∃ (n : ℕ) (T : Phylogeny m n) (p : Fin n → ℝ),
      T.valid ∧ T.binary ∧ allowed r T.tree p ∧ positiveLikelihood T p A ∧
      (∀ x : Fin m → Fin r, modifiedProbability T p x = spanningPattern A G x) ∧
      cost T p A = spanningCost A G ∧
      ∀ (s : ℕ) (U : Phylogeny m s) (q : Fin s → ℝ),
        U.valid → allowed r U.tree q → positiveLikelihood U q A →
        cost T p A ≤ factor m * cost U q A ∧
        ordinaryCost T p A ≤ factor m * ordinaryCost U q A := by
-- END APPROX TARGET
  -- The integer-key MST minimizes the pair loss; delete the heaviest edge of the cycle.
  sorry

-- BEGIN SHARP TARGET
/-- Theorem 3, the singleton-column family approaches the claimed modified-loss factor. -/
theorem singleton_sharpness (m r : ℕ) [NeZero r] (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Tendsto (fun k : ℕ => ((m-1 : ℕ) : ℝ) * pairWeight r k 2 /
      optimum (singletonAlignment m k r)) atTop (𝓝 (factor m)) := by
-- END SHARP TARGET
  -- Squeeze by the star with one expected change per edge in the retained assignment.
  sorry

end LikelihoodMST
