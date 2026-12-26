import MultistateRecovery.Probability
open scoped Classical

namespace MultistateRecovery

open Finset

noncomputable section

-- TARGET paper_occupancy_exact
theorem paper_occupancy_exact (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) :
    (smallWords X A k).card =
      ∑ board ∈ (univ : Finset A).powerset.filter (fun board => board.card ≤ k),
        (exactSupportWords X board).card := by
  exact occupancy_exact k
-- END TARGET

-- TARGET paper_occupancy_upper
theorem paper_occupancy_upper (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    (smallWords X A k).card ≤ (Fintype.card A).choose k * k ^ Fintype.card X := by
  exact occupancy_upper k hk
-- END TARGET

-- TARGET paper_occupancy_lower
theorem paper_occupancy_lower (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    k ^ Fintype.card X ≤ (smallWords X A k).card := by
  exact occupancy_lower k hk
-- END TARGET

-- TARGET paper_compatibility_filter
theorem paper_compatibility_filter (X : Type*) [Fintype X] (r : ℕ) (hr : 2 ≤ r)
    (f g : Character X r) (h : PairCompatible f g) : SparsePair f g := by
  exact compatible_sparse hr f g h
-- END TARGET

-- TARGET paper_degree_product
theorem paper_degree_product (r : ℕ) (d : Fin r → ℕ)
    (hsum : ∑ i, d i ≤ 2 * r - 1) : ∏ i, d i ≤ 2 ^ (r - 1) := by
  exact degree_product_bound r d hsum
-- END TARGET

-- TARGET paper_anchor_exact
theorem paper_anchor_exact (X : Type*) [Fintype X] (r : ℕ) (f : Character X r)
    (board : Finset (Fin r × Fin r)) :
    (fixedAllowed f board).card = ∏ i, (row r board i).card ^ classSize f i := by
  exact fixedAllowed_card f board
-- END TARGET

-- TARGET paper_anchor_count
theorem paper_anchor_count (X : Type*) [Fintype X] (r m : ℕ) (hr : 2 ≤ r)
    (f : Character X r) (hbalance : ∀ i, m ≤ classSize f i) :
    (fixedSmall f).card ≤ coverConstant r *
      (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
  exact anchor_count_upper hr f hbalance
-- END TARGET

-- TARGET paper_anchor_separation
theorem paper_anchor_separation (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (a b : I) (h : AnchorSeparated G S a b) :
    DegreeSeparated G S := by
  exact anchors_give_degree_separation G S a b h
-- END TARGET

-- TARGET paper_signal_size
theorem paper_signal_size (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : height G = S.card := by
  exact height_exact G S h
-- END TARGET

-- TARGET paper_recovery
theorem paper_recovery (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : recovered G = S := by
  exact recovery_exact G S h
-- END TARGET

-- TARGET paper_unique_clique
theorem paper_unique_clique (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (C : Finset I)
    (hC : Clique G C) (hsize : S.card ≤ C.card) : C = S := by
  exact unique_maximum_clique G S h C hC hsize
-- END TARGET

-- TARGET paper_unique_feasible
theorem paper_unique_feasible (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (Feasible : Finset I → Prop)
    (hS : Feasible S) (hnecessary : ∀ C, Feasible C → Clique G C) :
    Feasible S ∧ ∀ C, Feasible C → S.card ≤ C.card → C = S := by
  exact unique_maximum_feasible G S h Feasible hS hnecessary
-- END TARGET

-- TARGET paper_pair_probability
theorem paper_pair_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω) (f g : Ω → Character X r)
    (hpair : UniformMap P (fun ω => pairWord (f ω) (g ω))) :
    probability P (fun ω => SparsePair (f ω) (g ω)) ≤ pairBound r (Fintype.card X) := by
  exact uniform_pair_bound hr P f g hpair
-- END TARGET

-- TARGET paper_anchor_probability
theorem paper_anchor_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (f : Character X r) (g : Ω → Character X r) (hg : UniformMap P g)
    (hbalance : ∀ i, m ≤ classSize f i) :
    probability P (fun ω => SparsePair f (g ω)) ≤ anchorBound r m := by
  exact uniform_anchor_bound hr P f g hg hbalance
-- END TARGET

-- TARGET paper_bad_probability
theorem paper_bad_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m M : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (a b : Character X r) (noise : Fin M → Ω → Character X r)
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize a i) (hb : ∀ i, m ≤ classSize b i) :
    probability P (BadSample a b noise) ≤ failureBound r (Fintype.card X) m M := by
  exact bad_sample_bound hr P a b noise hnoise ha hb
-- END TARGET

-- TARGET paper_recovery_probability
theorem paper_recovery_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r K M m : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (a b : Fin K) (hab : a ≠ b)
    (hsignal : ∀ i j, i ≠ j → SparsePair (signal i) (signal j))
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize (signal a) i)
    (hb : ∀ i, m ≤ classSize (signal b) i) :
    probability P (fun ω => recovered (sparseGraph (mixedColumns signal noise ω)) ≠
      signalSet K M) ≤ failureBound r (Fintype.card X) m M := by
  exact recovery_probability hr P signal noise a b hab hsignal hnoise ha hb
-- END TARGET

end

end MultistateRecovery
