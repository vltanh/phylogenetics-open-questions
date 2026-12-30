module

public import SimpleTriplets

@[expose] public section
namespace SimpleTripletsChallenge

open SimpleTriplets Finset

theorem common_clade_test (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (C : Taxa) (hc : C.Nonempty) (hs : C ⊆ a.labels) :
    SN (Data a b) C ↔ C ∈ a.clades ∩ b.clades := by
  exact SimpleTriplets.common_clade_test a b ha hb hx C hc hs

theorem prime_sn_trivial (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hp : NoSharedCluster a b) {C : Taxa}
    (hc : C.Nonempty) (hs : C ⊆ a.labels) (h : SN (Data a b) C) :
    C.card ≤ 1 ∨ C = a.labels := by
  exact SimpleTriplets.prime_sn_trivial a b ha hb hx hp hc hs h

theorem data_well_formed (a b : Tree) : WellFormed a.labels (Data a b) := by
  exact SimpleTriplets.data_well_formed a b

theorem simple_from_sn {N : Network} {X : Taxa} {T : Profile}
    (req : WellFormed X T) (fit : Fits N X T) (hn : 3 ≤ X.card)
    (no : ∀ C ⊆ X, C.Nonempty → SN T C → C.card ≤ 1 ∨ C = X) : Simple N X := by
  exact SimpleTriplets.simple_from_sn req fit hn no

theorem every_witness_simple (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 3 ≤ a.labels.card) (hp : NoSharedCluster a b)
    (N : Network) (hN : Fits N a.labels (Data a b)) : Simple N a.labels := by
  exact SimpleTriplets.every_witness_simple a b ha hb hx hn hp N hN

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem stacked (law : CostLaws s) (p : Pair a b) (hn : 2 ≤ a.labels.card)
    (m : ℕ) (hm : 1 ≤ m) (z : ℕ) (F : Taxa) :
    ∃ c d, Marked c d z ∧ c.labels.card = m * (a.labels.card - 1) + 1 ∧
      Disjoint (c.labels.erase z) F ∧ ordered s c d = m * ordered s a b := by
  exact SimpleTriplets.stacked law p hn m hm z F

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem separated_outgroups (law : CostLaws s) (x y : ℕ) (a b : Tree)
    (p : Pair (a.out x) (b.out y)) (hx : x ∉ a.labels) (hy : y ∉ b.labels) (ne : x ≠ y)
    (S : Taxa) (nx : x ∉ S) (ny : y ∉ S) (sub : S ⊆ (a.out x).labels)
    (neS : S.Nonempty) :
    s (a.out x) (b.out y) S + 1 ≤ s (a.out x) (b.out y) (insert x (insert y S)) := by
  exact SimpleTriplets.separated_outgroups law x y a b p hx hy ne S nx ny sub neS

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem wrap_prime (m : Marked a b z) (hx : x ∉ a.labels) :
    NoSharedCluster (a.out x) (b.augment x z) := by
  exact SimpleTriplets.wrap_prime m hx

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem wrap_cost (law : CostLaws s) (m : Marked a b z) (hx : x ∉ a.labels) :
    ordered s a b ≤ ordered s (a.out x) (b.augment x z) ∧
      ordered s (a.out x) (b.augment x z) ≤ ordered s a b + 1 := by
  exact SimpleTriplets.wrap_cost law m hx

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem exact_wrap (law : CostLaws s) (m : Marked a b z)
    (hx : x ∉ a.labels) (hy : y ∉ a.labels) (ne : x ≠ y) :
    Pair ((a.out y).out x) ((b.augment x z).out y) ∧
    NoSharedCluster ((a.out y).out x) ((b.augment x z).out y) ∧
    ordered s ((a.out y).out x) ((b.augment x z).out y) = ordered s a b + 1 := by
  exact SimpleTriplets.exact_wrap law m hx hy ne

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem prime_opt (opt : Optima s) (p : Pair a b) (sz : 3 ≤ a.labels.card)
    (pr : NoSharedCluster a b) :
    Opt (SimpleFeasible a.labels (Data a b)) (ordered s a b) := by
  exact SimpleTriplets.prime_opt opt p sz pr

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem bounded_overhead (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card)
    (h m : Nat) (hh : Opt (HybridFeasible a b) h) (hm : 1 ≤ m) :
    ∃ A B r, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ 3 ≤ A.labels.card ∧
      A.labels.card ≤ 2 + m * (a.labels.card - 1) ∧ NoSharedCluster A B ∧
      Opt (SimpleFeasible A.labels (Data A B)) r ∧ m*h ≤ r ∧ r ≤ m*h+1 := by
  exact SimpleTriplets.bounded_overhead law opt a b ha hb hx hn h m hh hm

end

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem exact_reduction (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (p : Pair a b) (hn : 2 ≤ a.labels.card) (m : ℕ) (hm : 1 ≤ m) :
    ∃ A B, Pair A B ∧ A.labels.card = m * (a.labels.card - 1) + 3 ∧
      NoSharedCluster A B ∧ Opt (SimpleFeasible A.labels (Data A B)) (m * ordered s a b + 1) ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (m*k+1) := by
  exact SimpleTriplets.exact_reduction law opt a b p hn m hm

end

theorem threshold_of_double_bounds {h r : Nat} (hl : 2*h ≤ r) (hu : r ≤ 2*h+1) (k : Nat) :
    h ≤ k ↔ r ≤ 2*k+1 := by
  exact SimpleTriplets.threshold_of_double_bounds hl hu k

section
variable {a b : Tree} {x y z : ℕ} {s : Cost}

theorem simultaneous_thresholds (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card) :
    ∃ A B, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ NoSharedCluster A B ∧
      3 ≤ A.labels.card ∧ A.labels.card ≤ 2 * a.labels.card ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (2*k+1) := by
  exact SimpleTriplets.simultaneous_thresholds law opt a b ha hb hx hn

end

theorem local_unique : Set.InjOn overlay (orderedWords : Set (ℕ × ℕ)) := by
  exact SimpleTriplets.local_unique

section
variable {a b : Tree}

theorem internal_cost {S : Taxa} (p : Pair a b) (pr : NoSharedCluster a b)
    (sub : S ⊂ a.labels) (cl : ClosedBy (a.clades ∪ b.clades) S) :
    S.card.choose 2 ≤ (crowded (ambiguous a.labels (Data a b)) S).card := by
  exact SimpleTriplets.internal_cost p pr sub cl

end

theorem prime_distance (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) :
    (a.labels.card - 1).choose 2 ≤ (ambiguous a.labels (Data a b)).card := by
  exact SimpleTriplets.prime_distance a b p pr n

theorem prime_connected (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) (f : ℕ → ℕ → Bool)
    (align : Aligned (ambiguous a.labels (Data a b)) f) :
    ∃ v, ∀ x ∈ a.labels, ∀ y ∈ a.labels, x ≠ y → f x y = v := by
  exact SimpleTriplets.prime_connected a b p pr n f align

theorem common_flip (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) (bit : Taxa → Bool)
    (pairwise : ∀ t ∈ ambiguous a.labels (Data a b), ∀ u ∈ ambiguous a.labels (Data a b),
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ u → y ∈ u → bit t = bit u) :
    ∃ v, ∀ t ∈ ambiguous a.labels (Data a b), bit t = v := by
  exact SimpleTriplets.common_flip a b p pr n bit pairwise

end SimpleTripletsChallenge
