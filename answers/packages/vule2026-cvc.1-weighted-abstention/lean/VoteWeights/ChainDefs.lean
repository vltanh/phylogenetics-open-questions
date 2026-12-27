module

public import VoteWeights.Defs

@[expose] public noncomputable section

namespace VoteWeights

open scoped Classical

inductive ChainSite (d : ℕ) where
  | core (j : Fin d)
  | left
  | right
  deriving DecidableEq, Fintype

abbrev ChainVertex (N d : ℕ) := Fin (N + 1) × ChainSite d

def bridgeStart {N : ℕ} (d : ℕ) (i : Fin N) : ChainVertex N d := (i.castSucc, .right)

def bridgeEnd {N : ℕ} (d : ℕ) (i : Fin N) : ChainVertex N d := (i.succ, .left)

/-- Each cell spans a clique. Neighboring cells have a single possible edge
between their facing ports. -/
def chainGraph {N : ℕ} (d : ℕ) (b : Fin N → Bool) : SimpleGraph (ChainVertex N d) :=
  SimpleGraph.fromRel fun x y => x.1 = y.1 ∨
    ∃ i, b i = true ∧ x = bridgeStart d i ∧ y = bridgeEnd d i

def chainDetached {N : ℕ} (d : ℕ) (v : Fin N → Vote) (x : ChainVertex N d) : Prop :=
  ∃ i, v i = .abstain ∧ (x = bridgeStart d i ∨ x = bridgeEnd d i)

/-- A voter merges cells along its positive votes, then gives each port
of an abstained link its own singleton label. -/
def chainVoter {N : ℕ} (d : ℕ) (v : Fin N → Vote) : Setoid (ChainVertex N d) :=
  let G := chainGraph d (fun i => decide (v i = .yes))
  Setoid.ker (fun x : ChainVertex N d =>
    if chainDetached d v x then Sum.inr x else Sum.inl (G.connectedComponentMk x))

def singletonClass {X : Type*} (P : Setoid X) (x : X) : Prop := ∀ y, P x y → y = x

def clusterVote {X : Type*} (P : Setoid X) (x y : X) : Vote :=
  if singletonClass P x ∨ singletonClass P y then .abstain
  else if P x y then .yes else .no

def chainVote {N : ℕ} (d : ℕ) (v : Fin N → Vote) (x y : ChainVertex N d) : Vote :=
  clusterVote (chainVoter d v) x y

def weightedSupport {k : ℕ} (w : Fin k → ℕ) (v : Fin k → Vote) : Bool :=
  let yes := ∑ i, if v i = .yes then w i else 0
  let eligible := ∑ i, if v i ≠ .abstain then w i else 0
  decide (0 < yes ∧ eligible ≤ 2 * yes)

def weightedGraph {k : ℕ} {X : Type*} (G : SimpleGraph X) (w : Fin k → ℕ)
    (P : Fin k → Setoid X) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y =>
    G.Adj x y ∧ weightedSupport w (fun j => clusterVote (P j) x y) = true

end VoteWeights
