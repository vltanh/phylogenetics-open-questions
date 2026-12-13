import SeparatorDefects.Defs

namespace SeparatorDefectsChallenge

open SeparatorDefects
open scoped BigOperators Classical

variable {V W T C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem separator_description (G H : SimpleGraph V) (included : G ≤ H)
    (M : TreeModel H W) (S A B : Finset V)
    (fullA : Full G S A) (fullB : Full G S B) (parts : Disjoint A B) :
    (Disjoint (region M A) (region M B) →
      ∃ a b, M.host.Adj a b ∧ S ⊆ bag M a b ∧
        S \ touched G H = bag M a b \ touched G H) ∧
    ((region M A ∩ region M B).Nonempty →
      (∀ w, w ∈ region M A ∩ region M B ↔
        ∃ a ∈ A, ∃ b ∈ B, s(a, b) ∈ fill G H ∧ w ∈ M.support a ∩ M.support b) ∧
      (∀ v, v ∉ touched G H →
        (v ∈ S ↔ (M.support v ∩ region M A ∩ region M B).Nonempty))) := by
  sorry

theorem separator_and_ilp_bounds (G H : SimpleGraph V) (included : G ≤ H)
    (M : TreeModel H W) (color : V → C) :
    let x := (touched G H).card
    let rho := overlapBound G H
    (separators G).card ≤ 2 ^ x * hostEdges M + rho ∧
    (noncliqueSeparators G).card ≤ 2 ^ x * dirtyBags G M + rho ∧
    (Proper H color → (illegal G color).card ≤ rho) ∧
    («variables» G color).card ≤ 2 ^ x * dirtyBags G M + rho ∧
    (Proper H color →
      (illegal G color).card + («variables» G color).card.choose 2 ≤
        rho + (2 ^ x * dirtyBags G M + rho).choose 2) := by
  sorry

theorem grouped_defects [Fintype T] [DecidableEq T] [Fintype C]
    (H : SimpleGraph V) (M : TreeModel H W) (sample : T → W) (root : T)
    (color : V → C) (groups : C → List (Finset T)) (states : V → Finset T)
    (groupsAreCuts : ∀ c cut, cut ∈ groups c → CutClade M.host sample root cut)
    (realized : FromGroups color states groups)
    (hulls : ∀ v, Hull M.host sample (states v) (M.support v)) :
    let G := actualIntersections states
    let t := (exceptional M.host sample root states).card
    let beta := rootDefects G H root states
    G ≤ H ∧ Proper H color ∧ t ≤ nestedCount groups ∧
    (∀ u v, s(u, v) ∈ fill G H →
      (u ∈ exceptional M.host sample root states ∧
        (v ∈ exceptional M.host sample root states ∨ root ∈ states v)) ∨
      (v ∈ exceptional M.host sample root states ∧
        (u ∈ exceptional M.host sample root states ∨ root ∈ states u))) ∧
    (touched G H).card ≤ t + beta ∧ (fill G H).card ≤ t.choose 2 + beta := by
  sorry

theorem additional_edge_losses (G G' H : SimpleGraph V)
    (masked : G' ≤ G) (included : G ≤ H) :
    let ell := (fill G' G).card
    (touched G' H).card ≤ (touched G H).card + 2 * ell ∧
    (fill G' H).card ≤ (fill G H).card + ell := by
  sorry

theorem loss_probabilities [Fintype T] [Fintype C] {E : Type} [Fintype E]
    (support : E → Finset T) (cells : E → C × C)
    (twoColors : ∀ e, (cells e).1 ≠ (cells e).2)
    (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    let q := 1 - (1 - p) ^ 2
    (∀ e, probability p (Lost (support e) (cells e).1 (cells e).2) = q ^ (support e).card) ∧
    (∑ mask : Mask T C, maskWeight p mask * (lostCount support cells mask : ℝ)) =
      (∑ e, q ^ (support e).card) ∧
    ∀ u : ℕ, probability p (fun mask => u < lostCount support cells mask) ≤
      (∑ e, q ^ (support e).card) / (u + 1 : ℕ) := by
  sorry

theorem exchangeable_pairs (M a : ℕ) (hM : 2 ≤ M) (ha : 0 < a) (divides : a ∣ M)
    (pairs : Finset (Fin M × Fin M)) (separate : ∀ xy ∈ pairs, xy.1 ≠ xy.2) :
    let within := fun σ : Equiv.Perm (Fin M) =>
      (pairs.filter (fun xy => (σ xy.1).val / a = (σ xy.2).val / a)).card
    ((∑ σ : Equiv.Perm (Fin M), (within σ : ℝ)) /
      Fintype.card (Equiv.Perm (Fin M))) =
      (pairs.card : ℝ) * ((a : ℝ) - 1) / ((M : ℝ) - 1) := by
  sorry

theorem rectangle_obstruction (G : SimpleGraph V) (color : V → C)
    (a a' b b' : V) (first : a ≠ a') (second : b ≠ b')
    (matchedA : color a = color a') (matchedB : color b = color b')
    (adjAB : G.Adj a b) (adjAB' : G.Adj a b')
    (adjA'B : G.Adj a' b) (adjA'B' : G.Adj a' b') :
    ∀ S : Finset V, Legal color S → a ∉ S → a' ∉ S →
      ReachInside G (Finset.univ \ S) a a' := by
  sorry

theorem cyclic_theta (r : ℕ) (hr : 2 ≤ r) :
    (illegal (theta r) thetaColor).card = 2 ^ r - 2 ∧
    («variables» (theta r) thetaColor).card = 2 * r + 1 ∧
    (∀ S ∈ illegal (theta r) thetaColor,
      Crosses (theta r) S {ThetaVertex.start, ThetaVertex.finish}) ∧
    (∀ S ∈ illegal (theta r) thetaColor, ∀ R ∈ illegal (theta r) thetaColor, S ≠ R →
      ∃ K ∈ «variables» (theta r) thetaColor,
        (Crosses (theta r) S K ∧ ¬ Crosses (theta r) R K) ∨
        (Crosses (theta r) R K ∧ ¬ Crosses (theta r) S K)) ∧
    (∃ H : SimpleGraph (ThetaVertex r), theta r ≤ H ∧ Proper H thetaColor ∧
      (fill (theta r) H).card = r + 1 ∧ Nonempty (TreeModel H (Fin (2 * r)))) ∧
    ∀ (p : ℕ) (H : SimpleGraph (ThetaVertex r)), theta r ≤ H →
      Nonempty (TreeModel H (Fin p)) → r + 1 ≤ (fill (theta r) H).card := by
  sorry

end SeparatorDefectsChallenge
