import MultistateRecovery.Defs

open scoped Classical
open Finset BigOperators

noncomputable section
namespace MultistateRecoveryChallenge
open MultistateRecovery

theorem paper_occupancy_exact (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) :
    (smallWords X A k).card =
      ∑ board ∈ (univ : Finset A).powerset.filter (fun board => board.card ≤ k),
        (exactSupportWords X board).card := by
  sorry

theorem paper_occupancy_upper (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    (smallWords X A k).card ≤ (Fintype.card A).choose k * k ^ Fintype.card X := by
  sorry

theorem paper_occupancy_lower (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    k ^ Fintype.card X ≤ (smallWords X A k).card := by
  sorry

theorem paper_compatibility_filter (X : Type*) [Fintype X] (r : ℕ) (hr : 2 ≤ r)
    (f g : Character X r) (h : PairCompatible f g) : SparsePair f g := by
  sorry

theorem paper_degree_product (r : ℕ) (d : Fin r → ℕ)
    (hsum : ∑ i, d i ≤ 2 * r - 1) : ∏ i, d i ≤ 2 ^ (r - 1) := by
  sorry

theorem paper_anchor_exact (X : Type*) [Fintype X] (r : ℕ) (f : Character X r)
    (board : Finset (Fin r × Fin r)) :
    (fixedAllowed f board).card = ∏ i, (row r board i).card ^ classSize f i := by
  sorry

theorem paper_anchor_count (X : Type*) [Fintype X] (r m : ℕ) (hr : 2 ≤ r)
    (f : Character X r) (hbalance : ∀ i, m ≤ classSize f i) :
    (fixedSmall f).card ≤ coverConstant r *
      (2 ^ ((r - 1) * m) * r ^ (Fintype.card X - r * m)) := by
  sorry

theorem paper_anchor_separation (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (a b : I) (h : AnchorSeparated G S a b) :
    DegreeSeparated G S := by
  sorry

theorem paper_signal_size (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : height G = S.card := by
  sorry

theorem paper_recovery (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) : recovered G = S := by
  sorry

theorem paper_unique_clique (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (C : Finset I)
    (hC : Clique G C) (hsize : S.card ≤ C.card) : C = S := by
  sorry

theorem paper_unique_feasible (I : Type*) [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (h : DegreeSeparated G S) (Feasible : Finset I → Prop)
    (hS : Feasible S) (hnecessary : ∀ C, Feasible C → Clique G C) :
    Feasible S ∧ ∀ C, Feasible C → S.card ≤ C.card → C = S := by
  sorry

theorem paper_pair_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω) (f g : Ω → Character X r)
    (hpair : UniformMap P (fun ω => pairWord (f ω) (g ω))) :
    probability P (fun ω => SparsePair (f ω) (g ω)) ≤ pairBound r (Fintype.card X) := by
  sorry

theorem paper_anchor_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (f : Character X r) (g : Ω → Character X r) (hg : UniformMap P g)
    (hbalance : ∀ i, m ≤ classSize f i) :
    probability P (fun ω => SparsePair f (g ω)) ≤ anchorBound r m := by
  sorry

theorem paper_bad_probability (Ω X : Type*) [Fintype Ω] [Fintype X]
    (r m M : ℕ) (hr : 2 ≤ r) (P : FiniteLaw Ω)
    (a b : Character X r) (noise : Fin M → Ω → Character X r)
    (hnoise : PairwiseUniformNoise P noise)
    (ha : ∀ i, m ≤ classSize a i) (hb : ∀ i, m ≤ classSize b i) :
    probability P (BadSample a b noise) ≤ failureBound r (Fintype.card X) m M := by
  sorry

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
  sorry

end MultistateRecoveryChallenge
