module
public import WeightedNetworks.Results
public section

namespace WeightedNetworksChallenge
open WeightedNetworks

theorem rect_partition (X A B C : Taxa) (D : Fin 3 → Taxa) (w : Weight)
    (hd : blocks X D) (ha : A ⊆ X) (hb : B ⊆ X) (hc : C ⊆ X) :
    box w A B C = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      box w (A ∩ D i) (B ∩ D j) (C ∩ D k) :=
  WeightedNetworks.rect_partition X A B C D w hd ha hb hc

theorem signed_constraints (X : Taxa) (P Q : Profile) (k : Nat) (w : Weight) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q) (hopt : optimal X k (boosted X P Q w) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → score X w M ≤ score X w N :=
  WeightedNetworks.signed_constraints X P Q k w N hp hq hex hopt

theorem signed_constraints_feasible_iff (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Weight) (N : Network) (hp : WellFormed X P) (hq : WellFormed X Q)
    (hopt : optimal X k (boosted X P Q w) N) :
    (∃ M, feasible X k M ∧ fits M P Q) ↔ fits N P Q :=
  WeightedNetworks.signed_constraints_feasible_iff X P Q k w N hp hq hopt

theorem signed_constraints_decode (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Weight) (N : Network) (hp : WellFormed X P) (hq : WellFormed X Q)
    (hopt : optimal X k (boosted X P Q w) N) :
    ((score X (boosted X P Q w) N + ∑ t ∈ triplets X, |w t|) / bonus X w = (P.card : ℤ)) ↔
      ∃ M, feasible X k M ∧ fits M P Q :=
  WeightedNetworks.signed_constraints_decode X P Q k w N hp hq hopt

theorem rational_weight_encoding (X : Taxa) (w : Triplet → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ v : Weight, ∀ t ∈ triplets X, (v t : ℚ) = (d : ℚ) * w t :=
  WeightedNetworks.rational_weight_encoding X w

theorem rational_signed_constraints (X : Taxa) (P Q : Profile) (k : Nat)
    (w : Triplet → ℚ) (d : ℕ) (hd : 0 < d) (v : Weight)
    (hCode : ∀ t ∈ triplets X, (v t : ℚ) = (d : ℚ) * w t) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q)
    (hopt : optimal X k (boosted X P Q v) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → rationalScore X w M ≤ rationalScore X w N :=
  WeightedNetworks.rational_signed_constraints X P Q k w d hd v hCode N hp hq hex hopt

end WeightedNetworksChallenge
