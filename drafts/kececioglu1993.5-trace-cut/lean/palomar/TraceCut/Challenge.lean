import TraceCut.Defs

/- Intentional problem placeholders; the implementation and Solution have none.
   This package is a manually reviewed, UNCOMPILED draft. -/
namespace TraceCutChallenge
open TraceCut

theorem optimum_exact {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    IsGreatest {m : ℕ | ∃ A : Alignment n, score p a b A = m}
      (optimumFormula p a b) := by
  sorry

theorem greedy_certificate {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) :
    (∀ (i : Fin n) c d, ¬ ComponentArc ImmediatelyBefore i c d) ∧
    (∀ i : Fin n, ComponentArc Before i .left .anchors ∧ ComponentArc Before i .anchors .left) ∧
    (∀ (i : Fin n) c, MinimumColumn p a b i c ↔ c = .left) ∧
    score p a b (greedyAlignment n) = a + b := by
  sorry

theorem burn_prefix_all_left (a b : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, p < a ∧ p < b) :
    burnPrefix a b ps = List.replicate ps.length FrontChoice.left := by
  sorry

theorem anchor_minimum_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : AnchorChoice) : MinimumAnchor a b c ↔ c = .all := by
  sorry

theorem no_constant_factor (K : ℕ) :
    K * score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  sorry

theorem forward_reverse_scores {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    max (score p a b (greedyAlignment n))
      (score (fun i => p i.rev) b a (greedyAlignment n)) = a + b := by
  sorry

theorem no_constant_factor_bidirectional (K : ℕ) :
    K * max
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)))
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1))) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  sorry

theorem structural_certificate (n : ℕ) :
    PairwiseCompatible n ∧
    (∀ v : Vertex n, (neighbors v).card ≤ 2) ∧
    (∀ e : Edge n, (neighbors (endpoints e).1).card = 1) := by
  sorry

end TraceCutChallenge
