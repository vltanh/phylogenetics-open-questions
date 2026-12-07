import LocalPairMatrices.Results

open scoped BigOperators

namespace LocalPairMatricesChallenge

open LocalPairMatrices

theorem likelihood_normalized {α : Type} [Fintype α] {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m))
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : (∑ a, p a) = 1) (hq : (∑ b, q b) = 1)
    (hPair : ∀ i j, (∑ a, ∑ b, emission i j a b) = 1) :
    ∑ x : Fin n → α, ∑ y : Fin m → α, likelihood p q emission matching x y = 1 :=
  LocalPairMatrices.likelihood_normalized p q emission matching hLeft hRight hp hq hPair

theorem likelihood_eq_background_mul_odds {α : Type} {n m : ℕ}
    (p q : α → ℚ) (emission : Fin n → Fin m → α → α → ℚ)
    (matching : List (Fin n × Fin m)) (x : Fin n → α) (y : Fin m → α)
    (hLeft : (matching.map Prod.fst).Nodup) (hRight : (matching.map Prod.snd).Nodup)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b) :
    likelihood p q emission matching x y =
      background p q x y *
        (matching.map (fun (i,j) => emission i j (x i) (y j) / (p (x i) * q (y j)))).prod :=
  LocalPairMatrices.likelihood_eq_background_mul_odds p q emission matching x y hLeft hRight hp hq

theorem block_prior_is_normalized (s : Shape) (prior : ℕ → ℚ)
    (hSupport : ∀ k : Fin (s.cap + 1), blockCount s k.val = 0 → prior k.val = 0)
    (hTotal : (∑ k : Fin (s.cap + 1), prior k.val) = 1) :
    terminalForward s countParameters (terminalPrior s prior) = 1 :=
  LocalPairMatrices.block_prior_is_normalized s prior hSupport hTotal

theorem independent_total_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds labelPrior : ℕ → ℕ → Fin R → ℚ) :
    terminalForward s (independent odds labelPrior) β = terminalForward s (collapsed odds labelPrior) β :=
  LocalPairMatrices.independent_total_collapse s β odds labelPrior

theorem local_label_collapse {R : ℕ} (s : Shape) (β : ℕ → ℚ)
    (odds labelPrior : ℕ → ℕ → Fin R → ℚ)
    (i j : ℕ) (hi : 0 < i ∧ i ≤ s.n) (hj : 0 < j ∧ j ≤ s.m) (r : Fin R) :
    mixtureOdds odds labelPrior i j * matchMass s (independent odds labelPrior) β i j r =
      labelPrior i j r * odds i j r * matchMass s (collapsed odds labelPrior) β i j 0 :=
  LocalPairMatrices.local_label_collapse s β odds labelPrior i j hi hj r

theorem equal_input_identity {α : Type} [Fintype α] [DecidableEq α]
    (p : α → ℚ) (η : ℚ) (hp : (∑ a, p a) = 1) :
    ∑ a, equalInput p η a a = η + (1 - η) * ∑ a, (p a)^2 :=
  LocalPairMatrices.equal_input_identity p η hp

theorem backward_total {R : ℕ} (s : Shape) (p : Parameters R) (β : ℕ → ℚ) :
    backward s p β start none = enumeratedTotal s p β :=
  LocalPairMatrices.backward_total s p β

end LocalPairMatricesChallenge
