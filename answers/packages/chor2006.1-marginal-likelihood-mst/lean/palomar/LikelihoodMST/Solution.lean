module

public import LikelihoodMST.Results

public section

namespace LikelihoodMSTChallenge

open LikelihoodMST Filter
open scoped BigOperators

/-- Lemma 1, the product-space inequality for events with read load at most two. -/
theorem read_two {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i, (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1)
    (E : J → (∀ i, Ω i) → Bool) (S : J → Finset ι)
    (hE : ∀ j x y, (∀ i ∈ S j, x i = y i) → E j x = E j y)
    (hS : ∀ i, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) :
    (eventMass w (fun x => decide (∀ j, E j x = true)))^2 ≤ ∏ j, eventMass w (E j) := by
  exact LikelihoodMST.read_two w hw E S hE hS

/-- The comparator's cyclic consecutive-leaf likelihood bound. -/
theorem cyclic_probability {m n r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (T : Phylogeny m n) (p : Fin n → ℝ) (hT : T.valid) (hp : allowed r T.tree p) :
    ∃ (order : Fin m ≃ Fin m) (q : Fin m → ℝ),
      (∀ i, 0 ≤ q i ∧ q i ≤ cutoff r) ∧
      ∀ x : Fin m → Fin r, (modifiedProbability T p x)^2 ≤
        ∏ i : Fin m, transition (q i) (x (order i)) (x (order (nextIndex i))) := by
  exact LikelihoodMST.cyclic_probability hm hr T p hT hp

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
  exact LikelihoodMST.entropy_mst_approximation hm hk hr A G hG

/-- Theorem 3, the singleton-column family approaches the claimed modified-loss factor. -/
theorem singleton_sharpness (m r : ℕ) [NeZero r] (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Tendsto (fun k : ℕ => ((m-1 : ℕ) : ℝ) * pairWeight r k 2 /
      optimum (singletonAlignment m k r)) atTop (𝓝 (factor m)) := by
  exact LikelihoodMST.singleton_sharpness m r hm hr

end LikelihoodMSTChallenge
