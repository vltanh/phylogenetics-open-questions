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

theorem tree_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 3 ^ X.card ∧ computes X 0 A :=
  WeightedNetworks.tree_circuit

theorem level_one_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 4 ^ X.card ∧ computes X 1 A :=
  WeightedNetworks.level_one_circuit

theorem fixed_level_circuit :
    ∃ f : Nat → Nat, ∀ k : Nat, 2 ≤ k → ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ f k * (5*k+1) ^ X.card ∧ computes X k A :=
  WeightedNetworks.fixed_level_circuit

theorem level_two_circuit :
    ∃ c : Nat, ∀ X : Taxa, X.Nonempty → ∃ A : Circuit,
      A.length ≤ c * 11 ^ X.card ∧ computes X 2 A :=
  WeightedNetworks.level_two_circuit

theorem signed_constraints (X : Taxa) (P Q : Profile) (k : Nat) (w : Weight) (N : Network)
    (hp : WellFormed X P) (hq : WellFormed X Q)
    (hex : ∃ M, feasible X k M ∧ fits M P Q) (hopt : optimal X k (boosted X P Q w) N) :
    fits N P Q ∧ ∀ M, feasible X k M → fits M P Q → score X w M ≤ score X w N :=
  WeightedNetworks.signed_constraints X P Q k w N hp hq hex hopt

end WeightedNetworksChallenge
