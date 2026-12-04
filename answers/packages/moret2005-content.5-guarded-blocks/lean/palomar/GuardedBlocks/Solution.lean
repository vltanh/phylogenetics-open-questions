module

public import GuardedBlocks.Main

@[expose] public section

namespace GuardedBlocksChallenge

open GuardedBlocks

variable {m : ℕ} {G V : Type*} [DecidableEq V]

/-- The concrete signed linear layout satisfies the adjacency and locality laws
    of Lemmas 1 and 3. -/
theorem linear_model {n : ℕ} (L : Layout n m) :
    ExactEncoding (LinearModel L) ∧ UnitFlips (LinearModel L) ∧
    LowerBound (LinearModel L) 1 ∧ TightFlip (LinearModel L) ∧
    ExitCost (LinearModel L) := by
  exact GuardedBlocksProof.linear_model L

/-- Signed words give partial matchings on their marker extremities. -/
theorem linear_adj_matching {n : ℕ} (g : LinearGenome n) :
    MatchingOK (LinearAdj g) := by
  exact GuardedBlocksProof.linear_adj_matching g

/-- The same local certificates hold when the move graph permits all DCJs,
    with arbitrary ancestral chromosome numbers. -/
theorem dcj_model {n : ℕ} (L : Layout n m)
    (hmatch : ∀ s, MatchingOK (LinearAdj ((LinearModel L).encode s))) :
    ExactEncoding (DCJModel L hmatch) ∧ UnitFlips (DCJModel L hmatch) ∧
    LowerBound (DCJModel L hmatch) 1 ∧ TightFlip (DCJModel L hmatch) ∧
    ExitCost (DCJModel L hmatch) := by
  exact GuardedBlocksProof.dcj_model L hmatch

/-- Lemma 1 and the weighted-move lower bound in Section 5. -/
theorem score_lower (M : MoveModel m G) (P : Problem m V) (value : Fin m → ℝ)
    (hvalue : ∀ i, BinaryOptimum P i (value i))
    (he : ExactEncoding M) (ρ : ℝ) (hρ : 0 ≤ ρ) (hbound : LowerBound M ρ)
    (h : History M P) :
    ρ * (∑ i, value i) ≤ Score h := by
  exact GuardedBlocksProof.score_lower M P value hvalue he ρ hρ hbound h

/-- Theorem 2, attainability by independent optimal binary assignments. -/
theorem score_attain (M : MoveModel m G) (P : Problem m V) (value : Fin m → ℝ)
    (hvalue : ∀ i, BinaryOptimum P i (value i))
    (he : ExactEncoding M) (hf : UnitFlips M) (hb : LowerBound M 1) :
    ∃ h : History M P, (∀ x, InFamily M (h.assignment x)) ∧ Score h = (∑ i, value i) := by
  exact GuardedBlocksProof.score_attain M P value hvalue he hf hb

/-- Theorem 4, every optimal assignment has the guarded form. -/
theorem all_optima (M : MoveModel m G) (P : Problem m V) (value : Fin m → ℝ)
    (hvalue : ∀ i, BinaryOptimum P i (value i))
    (he : ExactEncoding M) (hb : LowerBound M 1) (ht : TightFlip M)
    (hsym : ∀ a b c, M.move a b c → M.move b a c)
    (root : V) (hr : root ∈ P.observed) (hconn : ∀ v, HasPath P root v)
    (hpos : ∀ e ∈ P.edges, 0 < P.weight e)
    (h : History M P) (hoptimal : Score h = (∑ i, value i)) :
    ∀ v, InFamily M (h.assignment v) := by
  exact GuardedBlocksProof.all_optima M P value hvalue he hb ht hsym root hr hconn hpos h hoptimal

/-- Section 4, leaving the family has a quantitative cost gap. -/
theorem exit_gap (M : MoveModel m G) (P : Problem m V) (value : Fin m → ℝ)
    (hvalue : ∀ i, BinaryOptimum P i (value i))
    (he : ExactEncoding M) (hb : LowerBound M 1) (hx : ExitCost M)
    (hsym : ∀ a b c, M.move a b c → M.move b a c)
    (root : V) (hr : root ∈ P.observed) (hconn : ∀ v, HasPath P root v)
    (λmin : ℝ) (hλ : 0 < λmin) (hpos : ∀ e ∈ P.edges, λmin ≤ P.weight e)
    (h : History M P) (hoff : ∃ v, ¬ InFamily M (h.assignment v)) :
    (∑ i, value i) + λmin / 2 ≤ Score h := by
  exact GuardedBlocksProof.exit_gap M P value hvalue he hb hx hsym root hr hconn λmin hλ hpos h hoff

end GuardedBlocksChallenge
