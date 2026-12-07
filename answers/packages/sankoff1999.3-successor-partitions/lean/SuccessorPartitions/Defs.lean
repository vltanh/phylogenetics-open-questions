module

public import Mathlib

@[expose] public section

namespace SuccessorPartitions

open scoped BigOperators

abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

noncomputable instance partitionLocallyFinite (n : ℕ) : LocallyFiniteOrder (Partition n) := by
  classical
  exact Fintype.toLocallyFiniteOrder

noncomputable def configuration (n K : ℕ) (weight : Partition n → ℝ) (sigma : Partition n) : ℝ :=
  ∑ pi ∈ Finset.Iic sigma, (K : ℝ) ^ (-(pi.parts.card : ℤ)) * weight pi

noncomputable def inverted (n : ℕ) (p : Partition n → ℝ) (pi : Partition n) : ℝ :=
  ∑ sigma ∈ Finset.Iic pi, IncidenceAlgebra.mu ℝ sigma pi * p sigma

noncomputable def transition (K : Nat) (u : ℝ) (a b : Fin K) : ℝ :=
  (if a = b then u else 0) + (1 - u) / (K : ℝ)

noncomputable def quartetExpression (K : Nat) (ua ub uc ud ui : ℝ) : ℝ :=
  (K : ℝ) ^ (-2 : ℤ) * ua * ub * uc * ud * (1 - ui)

structure RootState (n : Nat) where
  closed : Finset (Finset (Fin n))
  rootBlock : Finset (Fin n)
  deriving DecidableEq

variable {n : ℕ}

def join (retain : Bool) (parent child : RootState n) : RootState n :=
  if retain then
    ⟨parent.closed ∪ child.closed, parent.rootBlock ∪ child.rootBlock⟩
  else
    ⟨parent.closed ∪ child.closed ∪
      (if child.rootBlock.Nonempty then {child.rootBlock} else ∅), parent.rootBlock⟩

def finish (state : RootState n) : Finset (Finset (Fin n)) :=
  if state.rootBlock.Nonempty then insert state.rootBlock state.closed else state.closed

inductive Rooted (n : Nat)
  | singleton (root : Option (Fin n))
  | attach (parent child : Rooted n) (u : ℝ)

noncomputable def weightedStates : Rooted n → List (RootState n × ℝ)
  | .singleton leaf =>
    [(⟨∅, if let some i := leaf then {i} else ∅⟩, 1)]
  | .attach parent child u =>
    (weightedStates parent).flatMap fun (a, wa) =>
      (weightedStates child).flatMap fun (b, wb) =>
        [(join true a b, wa * wb * u), (join false a b, wa * wb * (1 - u))]

noncomputable def rootStateMass (root : Rooted n) (state : RootState n) : ℝ :=
  ((weightedStates root).map fun (s, w) => if s = state then w else 0).sum


def quartetSide (shape : Fin 3) (i : Fin 4) : Bool :=
  i.val == 0 || i.val == shape.val + 1

def quartetConnected (shape : Fin 3) (mask : Finset (Fin 5)) (i j : Fin 4) : Bool :=
  (i == j) || (decide (i.castSucc ∈ mask) && decide (j.castSucc ∈ mask) &&
    (quartetSide shape i == quartetSide shape j || decide ((4 : Fin 5) ∈ mask)))

def componentCount (shape : Fin 3) (mask : Finset (Fin 5)) : ℕ :=
  ((List.finRange 4 |>.map fun i =>
    ((List.finRange 4).find? (quartetConnected shape mask i)).getD i).dedup).length

def quartetPattern (config : Fin 4) : Fin 4 → ℕ :=
  ![![0, 0, 1, 1], ![0, 0, 1, 2], ![0, 1, 2, 2], ![0, 1, 2, 3]] config

def quartetAllowed (shape : Fin 3) (mask : Finset (Fin 5)) (config : Fin 4) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    !quartetConnected shape mask i j || (quartetPattern config i == quartetPattern config j)

noncomputable def maskWeight (mask : Finset (Fin 5)) (u : Fin 5 → ℝ) : ℝ :=
  ∏ e, if e ∈ mask then u e else 1 - u e

noncomputable def quartetConfiguration (K : ℕ) (shape : Fin 3)
    (u : Fin 5 → ℝ) (config : Fin 4) : ℝ :=
  ∑ mask : Finset (Fin 5), (if quartetAllowed shape mask config then 1 else 0) *
    ((K : ℝ) ^ (-(componentCount shape mask : ℤ)) * maskWeight mask u)


noncomputable def forestWeights {n m : ℕ}
    (project : Finset (Fin m) → Partition n) (u : Fin m → ℝ) (pi : Partition n) : ℝ := by
  classical
  exact ∑ kept ∈ Finset.univ.filter (fun kept => project kept = pi),
    ∏ e, if e ∈ kept then u e else 1 - u e

end SuccessorPartitions
