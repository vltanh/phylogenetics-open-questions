import Mathlib

namespace MultistateRecoveryChallenge

open Finset

noncomputable section

def support {X A : Type*} [Fintype X] [DecidableEq A] (word : X → A) : Finset A :=
  univ.image word

def smallWords (X A : Type*) [Fintype X] [Fintype A] [DecidableEq A]
    (cutoff : ℕ) : Finset (X → A) := by
  classical
  exact univ.filter fun word => (support word).card ≤ cutoff

def covers (A : Type*) [Fintype A] [DecidableEq A] (cutoff : ℕ) : Finset (Finset A) :=
  univ.powersetCard cutoff

def allowedWords (X : Type*) [Fintype X] {A : Type*} [DecidableEq A]
    (board : Finset A) : Finset (X → A) := by
  classical
  exact Fintype.piFinset fun _ => board

def exactSupportWords (X : Type*) [Fintype X] {A : Type*} [Fintype A]
    [DecidableEq A] (board : Finset A) : Finset (X → A) := by
  classical
  exact univ.filter fun word => support word = board

abbrev Character (X : Type*) (r : ℕ) := X → Fin r

def pairWord {X : Type*} {r : ℕ} (f g : Character X r) : X → Fin r × Fin r :=
  fun x => (f x, g x)

def SparsePair {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) : Prop :=
  (support (pairWord f g)).card ≤ 2 * r - 1

def row (r : ℕ) (board : Finset (Fin r × Fin r)) (i : Fin r) : Finset (Fin r) :=
  univ.filter fun j => (i, j) ∈ board

def classSize {X : Type*} [Fintype X] {r : ℕ} (f : Character X r) (i : Fin r) : ℕ := by
  classical
  exact (univ.filter fun x => f x = i).card

def fixedAllowed {X : Type*} [Fintype X] {r : ℕ} (f : Character X r)
    (board : Finset (Fin r × Fin r)) : Finset (Character X r) := by
  classical
  exact Fintype.piFinset fun x => row r board (f x)

def fixedSmall {X : Type*} [Fintype X] {r : ℕ} (f : Character X r) :
    Finset (Character X r) := by
  classical
  exact univ.filter (SparsePair f)

def coverConstant (r : ℕ) : ℕ := (r * r).choose (2 * r - 1)

def pairBound (r n : ℕ) : ℝ :=
  (coverConstant r : ℝ) * ((2 * r - 1 : ℕ) / (r * r : ℝ)) ^ n

def anchorBound (r m : ℕ) : ℝ :=
  (coverConstant r : ℝ) * ((2 : ℝ) ^ (r - 1) / (r : ℝ) ^ r) ^ m

def incidence {r : ℕ} (board : Finset (Fin r × Fin r)) :
    SimpleGraph (Fin r ⊕ Fin r) where
  Adj u v := match u, v with
    | .inl i, .inr j => (i, j) ∈ board
    | .inr j, .inl i => (i, j) ∈ board
    | _, _ => False
  symm := by intro u v h; cases u <;> cases v <;> simpa using h
  loopless := by intro u; cases u <;> simp

instance incidenceAdjDecidable {r : ℕ} (board : Finset (Fin r × Fin r)) :
    DecidableRel (incidence board).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [incidence] <;> infer_instance

def PairCompatible {X : Type*} [Fintype X] {r : ℕ} (f g : Character X r) : Prop :=
  (incidence (support (pairWord f g))).IsAcyclic

def sparseGraph {X I : Type*} [Fintype X] {r : ℕ}
    (columns : I → Character X r) : SimpleGraph I :=
  SimpleGraph.fromRel fun i j => SparsePair (columns i) (columns j)

def neighbours {I : Type*} [Fintype I] (G : SimpleGraph I) (v : I) : Finset I := by
  classical
  exact univ.filter (G.Adj v)

def degree {I : Type*} [Fintype I] (G : SimpleGraph I) (v : I) : ℕ :=
  (neighbours G v).card

def Clique {I : Type*} (G : SimpleGraph I) (S : Finset I) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def rankSet {I : Type*} [Fintype I] (G : SimpleGraph I) (k : ℕ) : Finset I := by
  classical
  exact univ.filter fun v => k ≤ degree G v + 1

def height {I : Type*} [Fintype I] (G : SimpleGraph I) : ℕ := by
  classical
  exact (range (Fintype.card I + 1)).sup fun k =>
    if k ≤ (rankSet G k).card then k else 0

def recovered {I : Type*} [Fintype I] (G : SimpleGraph I) : Finset I :=
  rankSet G (height G)

def DegreeSeparated {I : Type*} [Fintype I] (G : SimpleGraph I) (S : Finset I) : Prop :=
  Clique G S ∧ ∀ v, v ∉ S → degree G v + 2 ≤ S.card

def AnchorSeparated {I : Type*} [Fintype I] (G : SimpleGraph I)
    (S : Finset I) (a b : I) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ Clique G S ∧
  (∀ u, u ∉ S → ∀ v, v ∉ S → ¬G.Adj u v) ∧
  (∀ v, v ∉ S → ¬G.Adj v a ∧ ¬G.Adj v b)

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

def probability {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then P.weight ω else 0

def UniformMap {Ω A : Type*} [Fintype Ω] [Fintype A]
    (P : FiniteLaw Ω) (f : Ω → A) : Prop :=
  ∀ a, probability P (fun ω => f ω = a) = 1 / (Fintype.card A : ℝ)

def PairwiseUniformNoise {Ω X : Type*} [Fintype Ω] [Fintype X] {r M : ℕ}
    (P : FiniteLaw Ω) (noise : Fin M → Ω → Character X r) : Prop :=
  (∀ i, UniformMap P (noise i)) ∧
  (∀ i j, i ≠ j → UniformMap P (fun ω => pairWord (noise i ω) (noise j ω)))

def noisePairs (M : ℕ) : Finset (Fin M × Fin M) :=
  (univ ×ˢ univ).filter fun ij => ij.1 < ij.2

def BadSample {Ω X : Type*} [Fintype X] {r M : ℕ}
    (a b : Character X r) (noise : Fin M → Ω → Character X r) (ω : Ω) : Prop :=
  (∃ i, SparsePair a (noise i ω) ∨ SparsePair b (noise i ω)) ∨
  (∃ ij ∈ noisePairs M, SparsePair (noise ij.1 ω) (noise ij.2 ω))

def failureBound (r n m M : ℕ) : ℝ :=
  2 * M * anchorBound r m + (M.choose 2 : ℝ) * pairBound r n

def signalSet (K M : ℕ) : Finset (Fin K ⊕ Fin M) :=
  univ.image Sum.inl

def mixedColumns {Ω X : Type*} {r K M : ℕ}
    (signal : Fin K → Character X r) (noise : Fin M → Ω → Character X r)
    (ω : Ω) : (Fin K ⊕ Fin M) → Character X r :=
  Sum.elim signal (fun j => noise j ω)

end


open Finset
noncomputable section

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

end

end MultistateRecoveryChallenge
