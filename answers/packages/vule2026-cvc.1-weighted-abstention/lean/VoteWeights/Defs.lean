module

public import Mathlib

@[expose] public section

open Filter
open scoped BigOperators

namespace VoteWeights

inductive Vote where
  | no
  | abstain
  | yes
  deriving DecidableEq, Fintype

def yesVotes {k : ℕ} (v : Fin k → Vote) : ℕ :=
  (Finset.univ.filter fun i => v i = Vote.yes).card

def eligibleVotes {k : ℕ} (v : Fin k → Vote) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ Vote.abstain).card

def majority {k : ℕ} (constrained : Bool) (v : Fin k → Vote) : Prop :=
  0 < yesVotes v ∧ (if constrained then eligibleVotes v else k) ≤ 2 * yesVotes v

def voteValue : Vote → ℝ
  | Vote.no => -1
  | Vote.abstain => 0
  | Vote.yes => 1

noncomputable def condVote (q r : ℝ) (y : Bool) : Vote → ℝ
  | Vote.abstain => 1 - q
  | Vote.yes => q * (if y then r else 1 - r)
  | Vote.no => q * (if y then 1 - r else r)

noncomputable def voteMass {k : ℕ} (q r : Fin k → ℝ)
    (y : Bool) (v : Fin k → Vote) : ℝ :=
  ∏ i : Fin k, condVote (q i) (r i) y (v i)

noncomputable def voteOdds {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (v : Fin k → Vote) : ℝ :=
  (π * voteMass q r true v) / ((1 - π) * voteMass q r false v)

noncomputable def accuracyOdds (r : ℝ) : Vote → ℝ
  | Vote.abstain => 1
  | Vote.yes => r / (1 - r)
  | Vote.no => (1 - r) / r

noncomputable def pairMoment {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) : ℝ :=
  ∑ v : Fin k → Vote, (π * voteMass q r true v +
    (1 - π) * voteMass q r false v) * voteValue (v i) * voteValue (v j)

def permitted {m r : ℕ} (fragment : Fin m → Option (Fin r))
    (u v : Fin 2 × Fin m) : Prop :=
  fragment u.2 = none ∨ fragment v.2 = none ∨
    (u.1 = v.1 ∧ fragment u.2 = fragment v.2)

noncomputable def crossPotential {m r : ℕ} (fragment : Fin m → Option (Fin r)) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin m × Fin m =>
    permitted fragment (0,e.1) (1,e.2)).card

noncomputable def degreeRate (c a : ℝ) : ℝ := a - c + c * Real.log (c / a)

noncomputable def cutWeight {X : Type*} [DecidableEq X]
    (graph : Finset (X × X)) (group side : Finset X) : ℕ :=
  ∑ u ∈ side, ∑ v ∈ group \ side,
    if (u,v) ∈ graph ∨ (v,u) ∈ graph then 1 else 0

def eligibleSide {X : Type*} (S A : Finset X) : Prop :=
  A.Nonempty ∧ A ⊂ S

inductive WCC {X : Type*} [DecidableEq X]
    (G : Finset (X × X)) (k : ℕ → ℝ) : Finset X → Finset (Finset X) → Prop
  | stop (S : Finset X)
      (h : ∀ A, eligibleSide S A → k S.card < (cutWeight G S A : ℝ)) :
      WCC G k S {S}
  | split (S A : Finset X) (L R : Finset (Finset X))
      (side : eligibleSide S A) (cheap : (cutWeight G S A : ℝ) ≤ k S.card)
      (minimal : ∀ B, eligibleSide S B → cutWeight G S A ≤ cutWeight G S B)
      (left : WCC G k A L) (right : WCC G k (S \ A) R) :
      WCC G k S (L ∪ R)

noncomputable def successProbability {m r : ℕ} (fragment : Fin m → Option (Fin r))
    (a b : ℝ) (k : ℕ → ℝ) : ℝ := by
  classical
  let V := Fin 2 × Fin m
  let edges := Finset.univ.filter fun e : V × V =>
    (e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 < e.2.2)) ∧
      permitted fragment e.1 e.2
  let planted := Finset.univ.image fun i : Fin 2 =>
    (Finset.univ : Finset V).filter fun x => x.1 = i
  let p := fun e : V × V => if e.1.1 = e.2.1 then a * Real.log (m : ℝ) / m
    else b * Real.log (m : ℝ) / (m : ℝ)^2
  exact ∑ G ∈ edges.powerset.filter (fun G => WCC G k Finset.univ planted),
    (∏ e ∈ G, p e) * (∏ e ∈ edges \ G, (1 - p e))

end VoteWeights
