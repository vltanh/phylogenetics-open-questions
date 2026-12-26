import CertifiedWeightedLs.Defs

noncomputable section

open scoped BigOperators
open CertifiedWeightedLs

namespace CertifiedWeightedLsChallenge

/-- Lemma 1, decomposition of the relaxed six-pair least-squares loss. -/
theorem pair_sum_projection (w d : Fin 3 × Fin 2 → ℝ) (x : Fin 3 → ℝ)
    (hw : ∀ p, 0 < w p) :
    (∀ y : Fin 3 × Fin 2 → ℝ, pairSums y = x →
      pairSumLoss (reciprocalWeights w) (pairSums d) x ≤ fitLoss Finset.univ w d y) ∧
    (∃ y : Fin 3 × Fin 2 → ℝ, pairSums y = x ∧
      fitLoss Finset.univ w d y = pairSumLoss (reciprocalWeights w) (pairSums d) x) := by
  sorry

/-- Lemma 1, the minimum over the rival split's relaxed cone, with attainment. -/
theorem quartet_projection (c s : Fin 3 → ℝ) (i j k : Fin 3)
    (hc : ∀ h, 0 < c h) (hi : distinctIndices i j k) :
    (∀ x, splitConstraint i j k x → localCost c s i j k ≤ pairSumLoss c s x) ∧
      ∃ x, splitConstraint i j k x ∧ pairSumLoss c s x = localCost c s i j k := by
  sorry

/-- Theorem 2, at least one block-sized set of paths goes through the vertex. -/
theorem crossing_paths {A₁ A₂ C : Type*} [Fintype A₁] [Fintype A₂] [DecidableEq C]
    (a₁ : A₁ → C) (a₂ : A₂ → C) (h : ∃ u v, a₁ u ≠ a₂ v) :
    min (Fintype.card A₁) (Fintype.card A₂) ≤ throughCount a₁ a₂ := by
  sorry

/-- Theorem 2, combine the two sets of paths through the common vertex. -/
theorem transversal_disagreement {A₁ A₂ B₁ B₂ C : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂] [DecidableEq C]
    (a₁ : A₁ → C) (a₂ : A₂ → C) (b₁ : B₁ → C) (b₂ : B₂ → C)
    (ha : ∃ x y, a₁ x ≠ a₂ y) (hb : ∃ x y, b₁ x ≠ b₂ y)
    (wrong : Finset ((A₁ × A₂) × (B₁ × B₂)))
    (hwrong : ∀ q, a₁ q.1.1 ≠ a₂ q.1.2 → b₁ q.2.1 ≠ b₂ q.2.2 → q ∈ wrong) :
    splitThreshold (Fintype.card A₁) (Fintype.card A₂)
      (Fintype.card B₁) (Fintype.card B₂) ≤ wrong.card := by
  sorry

/-- Theorem 2, the count when the exchanged distinguished leaves were in blocks 1.
    Relabel larger blocks to come first before applying this statement. -/
theorem sharp_exchange_count {A₁ A₂ B₁ B₂ : Type*}
    [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
    (a : A₁) (b : B₁) (wrong : Finset ((A₁ × A₂) × (B₁ × B₂)))
    (ha : Fintype.card A₂ ≤ Fintype.card A₁) (hb : Fintype.card B₂ ≤ Fintype.card B₁)
    (hexchange : ∀ q, q ∈ wrong ↔ q.1.1 = a ∧ q.2.1 = b) :
    wrong.card = splitThreshold (Fintype.card A₁) (Fintype.card A₂)
      (Fintype.card B₁) (Fintype.card B₂) := by
  sorry

/-- Section 3, discard any score-at-most-R tree that omits a certified split. -/
theorem count_certificate {Q : Type*} [DecidableEq Q]
    (quartets wrong : Finset Q) (cost : Q → ℝ) (R score : ℝ) (h : ℕ)
    (hsubset : wrong ⊆ quartets) (hcard : h ≤ wrong.card)
    (hloss : ∀ q ∈ wrong, cost q ≤ score) (hscore : score ≤ R)
    (hcert : (quartets.filter (fun q => cost q ≤ R)).card < h) : False := by
  sorry

/-- Section 3, pair packing gives the h-smallest cost bound in subset form. -/
theorem packing_certificate {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (pairs : Finset P) (quartets wrong : Finset Q) (localPairs : Q → Finset P)
    (loss cost «λ» : Q → ℝ) (pairLoss : P → ℝ) (lower : ℝ) (h : ℕ)
    (hsubset : wrong ⊆ quartets) (hcard : h ≤ wrong.card)
    (hpairs : ∀ q ∈ quartets, localPairs q ⊆ pairs)
    (hloss : ∀ p ∈ pairs, 0 ≤ pairLoss p)
    (hcost : ∀ q ∈ quartets, 0 ≤ cost q)
    (hlocal : ∀ q ∈ quartets, loss q = ∑ p ∈ localPairs q, pairLoss p)
    (hlower : ∀ q ∈ wrong, cost q ≤ loss q)
    (hnonneg : ∀ q ∈ quartets, 0 ≤ «λ» q)
    (hpacking : ∀ p ∈ pairs, ∑ q ∈ quartets.filter (fun q => p ∈ localPairs q), «λ» q ≤ 1)
    (hsmallest : ∀ s ⊆ quartets, s.card = h → lower ≤ ∑ q ∈ s, «λ» q * cost q) :
    lower ≤ ∑ p ∈ pairs, pairLoss p := by
  sorry

/-- Proposition 3, a lower bound on the global optimum from the candidate
    score and lower bounds on each class omitting a candidate split. -/
theorem global_lower_bound {Tree Edge : Type*} [DecidableEq Tree] [DecidableEq Edge]
    (trees : Finset Tree) (score : Tree → ℝ) (edges : Finset Edge)
    (displays : Tree → Edge → Prop) (R lower : ℝ) (edgeLower : Edge → ℝ)
    (hfull : ∀ t ∈ trees, (∀ e ∈ edges, displays t e) → R ≤ score t)
    (homit : ∀ t ∈ trees, ∀ e ∈ edges, ¬ displays t e → edgeLower e ≤ score t)
    (hR : lower ≤ R) (hedge : ∀ e ∈ edges, lower ≤ edgeLower e) :
    ∀ t ∈ trees, lower ≤ score t := by
  sorry

/-- Theorem 4, every minimizing labelled topology survives split certification.
    The supplied finsets are the complete topology set and its binary refinements. -/
theorem exact_refinement_search {Tree : Type*} [DecidableEq Tree]
    (all refinements : Finset Tree) (score : Tree → ℝ) (R : ℝ)
    (hsubset : refinements ⊆ all)
    (hkeep : ∀ t ∈ all, score t ≤ R → t ∈ refinements)
    (candidate : Tree) (hcandidate : candidate ∈ all) (hR : score candidate ≤ R) :
    ∃ t ∈ refinements, ∀ v ∈ all, score t ≤ score v := by
  sorry

/-- Theorem 4, independent resolutions of contracted components. -/
theorem refinement_bound (components : List ℕ) :
    (components.map oddProducts).prod ≤ oddProducts components.sum := by
  sorry

/-- Theorem 5, strict separation of rival relaxed costs under the distance margin.
    trueCost and rivalCost are distances to the corresponding closed sets. -/
theorem margin_certification {Q : Type*} (trueCost rivalCost : Q → ℝ)
    (gamma epsilon R : ℝ) (hmargin : epsilon < gamma / 2) (he : 0 ≤ epsilon)
    (hR : R ≤ epsilon ^ 2)
    (htrue : ∀ q, trueCost q ≤ epsilon)
    (hrival : ∀ q, gamma - epsilon ≤ rivalCost q) :
    ∀ q, trueCost q < rivalCost q ∧ R < (rivalCost q) ^ 2 := by
  sorry

/-- Theorem 5, rival relaxed cost for unit weights on a true quartet. -/
theorem unit_weight_margin (s h : ℝ) (hh : 0 < h) :
    localCost (fun _ => 2) ![s, s + 2 * h, s + 2 * h] 1 0 2 = 4 * h ^ 2 / 3 ∧
    localCost (fun _ => 2) ![s, s + 2 * h, s + 2 * h] 2 0 1 = 4 * h ^ 2 / 3 := by
  sorry

end CertifiedWeightedLsChallenge
