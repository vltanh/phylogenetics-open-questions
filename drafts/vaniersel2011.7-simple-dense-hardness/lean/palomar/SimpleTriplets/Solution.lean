module
public import SimpleTriplets.Results
public section

namespace SimpleTripletsChallenge
open SimpleTriplets

theorem common_clade_test (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (C : Taxa) (hc : C.Nonempty) (hs : C ⊆ a.labels) :
    SN (Data a b) C ↔ C ∈ a.clades ∩ b.clades :=
  SimpleTriplets.common_clade_test a b ha hb hx C hc hs

theorem every_witness_simple (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 3 ≤ a.labels.card) (hp : NoSharedCluster a b)
    (N : Network) (hN : Fits N a.labels (Data a b)) : Simple N a.labels :=
  SimpleTriplets.every_witness_simple a b ha hb hx hn hp N hN

theorem bounded_overhead (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card)
    (h m : Nat) (hh : Opt (HybridFeasible a b) h) (hm : 1 ≤ m) :
    ∃ A B r, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ 3 ≤ A.labels.card ∧
      A.labels.card ≤ 2 + m * (a.labels.card - 1) ∧ NoSharedCluster A B ∧
      Opt (SimpleFeasible A.labels (Data A B)) r ∧ m*h ≤ r ∧ r ≤ m*h+1 :=
  SimpleTriplets.bounded_overhead a b ha hb hx hn h m hh hm

theorem simultaneous_thresholds (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card) :
    ∃ A B, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ NoSharedCluster A B ∧
      3 ≤ A.labels.card ∧ A.labels.card ≤ 2 * a.labels.card ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (2*k+1) :=
  SimpleTriplets.simultaneous_thresholds a b ha hb hx hn

end SimpleTripletsChallenge
