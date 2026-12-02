import LocalPairMatrices.Defs

namespace LocalPairMatricesChallenge

open LocalPairMatrices

theorem likelihood_normalized {α : Type} [Fintype α] {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m))
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : (∑ a, p a) = 1) (hq : (∑ b, q b) = 1)
    (hPair : ∀ i j, (∑ a, ∑ b, emission i j a b) = 1) :
    ∑ x : Fin n → α, ∑ y : Fin m → α, likelihood p q emission matching x y = 1 := by
  sorry

theorem likelihood_eq_background_mul_odds {α : Type} {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m)) (x : Fin n → α) (y : Fin m → α)
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b) :
    likelihood p q emission matching x y =
      background p q x y *
        (matching.map (fun (i,j) => emission i j (x i) (y j) / (p (x i) * q (y j)))).prod := by
  sorry

theorem canonical_path_bijection (s : Shape) (matching : List (ℕ × ℕ))
    (hMatching : validMatching s matching) :
    ∃! path : Path 1,
      (path, 1) ∈ fullPaths s countParameters ∧ matchedPairs path = matching ∧
      (path.getLast?).any (fun final => decide (final.1.k = matchingBlocks matching)) = true := by
  sorry

theorem block_prior_is_normalized (s : Shape) (prior : ℕ → ℚ)
    (hSupport : ∀ k : Fin (s.cap + 1), blockCount s k.val = 0 → prior k.val = 0)
    (hTotal : (∑ k : Fin (s.cap + 1), prior k.val) = 1) :
    terminalForward s countParameters (terminalPrior s prior) = 1 := by
  sorry

theorem forward_backward_total {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) :
    terminalForward s p β = enumeratedTotal s p β ∧
      backward s p β start none = enumeratedTotal s p β := by
  sorry

theorem through_match_exact {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ)
    (i j : ℕ) (hi : 0 < i ∧ i ≤ s.n) (hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    matchMass s p β i j r = enumeratedMatch s p β i j r := by
  sorry

theorem independent_total_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds λ : ℕ → ℕ → Fin R → ℚ) :
    terminalForward s (independent odds λ) β = terminalForward s (collapsed odds λ) β := by
  sorry

theorem local_label_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds λ : ℕ → ℕ → Fin R → ℚ)
    (i j : ℕ) (hi : 0 < i ∧ i ≤ s.n) (hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    mixtureOdds odds λ i j * matchMass s (independent odds λ) β i j r =
      λ i j r * odds i j r * matchMass s (collapsed odds λ) β i j 0 := by
  sorry

theorem equal_input_identity {α : Type} [Fintype α] [DecidableEq α]
    (p : α → ℚ) (η : ℚ) (hp : (∑ a, p a) = 1) :
    ∑ a, equalInput p η a a = η + (1 - η) * ∑ a, (p a)^2 := by
  sorry

end LocalPairMatricesChallenge
