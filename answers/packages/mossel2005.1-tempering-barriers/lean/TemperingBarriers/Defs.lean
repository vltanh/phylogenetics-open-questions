module

public import Mathlib

/-! Definitions shared verbatim with the independent Palomar Challenge.
No construction of a phylogenetic likelihood, or proof of the published
Mossel--Vigoda likelihood estimates, is hidden in these definitions. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace TemperingBarriers

variable {I X W : Type*}

/-- Every replica lies in the same measurable basin. -/
def allIn (A : Set X) : Set (I → X) := Set.univ.pi (fun _ => A)

/-- One specified replica lies in the intermediate region; all other replicas
remain in the basin. The intermediate region will be disjoint from the basin. -/
def oneExit [DecidableEq I] (A C : Set X) (i : I) : Set (I → X) :=
  Set.univ.pi (fun j => if j = i then C else A)

/-- The possible destinations of a first local exit from `allIn A`. -/
def exitLayer [DecidableEq I] (A C : Set X) : Set (I → X) :=
  ⋃ i, oneExit A C i

/-- A permitted elementary transition: an arbitrary coordinate permutation,
or a move of exactly one coordinate along `R` (which may also leave it unchanged).
This permits arbitrary changes of continuous parameters within one replica. -/
def replicaStep (R : X → X → Prop) (x y : I → X) : Prop :=
  (∃ σ : Equiv.Perm I, ∀ i, y i = x (σ i)) ∨
  (∃ i, R (x i) (y i) ∧ ∀ j, j ≠ i → y j = x j)

/-- A state event pulled back to a trajectory probability space. -/
def atTime (Y : ℕ → W → X) (S : Set X) (t : ℕ) : Set W :=
  (Y t) ⁻¹' S

/-- Probability of an event after conditioning on a positive-probability event.
The positivity hypothesis is imposed by every theorem using this definition. -/
def conditionalEvent [MeasurableSpace W] (μ : Measure W) (S H : Set W) : ℝ :=
  μ.real (S ∩ H) / μ.real S

/-- Unnormalized joint-state mass at inverse temperature beta. For likelihood
tempering, `q` is the prior density. For posterior-density tempering, `q` is
the prior density raised to beta, in the fixed parameter coordinates. -/
def temperedMass [MeasurableSpace X] (m : Measure X)
    (ell q : X → ℝ) (beta : ℝ) (S : Set X) : ℝ :=
  ∫ x in S, Real.exp (beta * ell x) * q x ∂m

/-- The fifteen labelled unrooted binary topologies on five leaves. A topology
is encoded by its unordered pair of disjoint cherries. -/
abbrev Tree5 := Fin 15

def cherries (t : Tree5) : Finset (Finset (Fin 5)) :=
  ![{{1, 2}, {3, 4}}, {{1, 3}, {2, 4}}, {{1, 4}, {2, 3}},
    {{0, 2}, {3, 4}}, {{0, 3}, {2, 4}}, {{0, 4}, {2, 3}},
    {{0, 1}, {3, 4}}, {{0, 3}, {1, 4}}, {{0, 4}, {1, 3}},
    {{0, 1}, {2, 4}}, {{0, 2}, {1, 4}}, {{0, 4}, {1, 2}},
    {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}] t

/-- Quartet split after deleting a leaf, stored as its two unordered blocks. -/
def deleteLeaf (t : Tree5) (v : Fin 5) : Finset (Finset (Fin 5)) :=
  ((cherries t).filter (fun c => v ∉ c)).biUnion
    (fun c => {c, (Finset.univ.erase v) \ c})

/-- On five leaves this is the SPR/TBR graph: either an unchanged cherry is
retained, or pruning and regrafting one leaf retains the other quartet.
The graph correspondence is the elementary tree fact used in the paper. -/
def adjacent5 (s t : Tree5) : Prop :=
  s ≠ t ∧ ((cherries s ∩ cherries t).Nonempty ∨
    ∃ v : Fin 5, deleteLeaf s v = deleteLeaf t v)

/-- Mossel--Vigoda's first peak, ((1,2),3,(4,5)), with labels shifted to 0--4. -/
def peakOne : Tree5 := 6

/-- Their second peak in the Annals article: ((1,5),3,(2,4)). -/
def peakTwo : Tree5 := 8

end TemperingBarriers
-- END SHARED DEFINITIONS
