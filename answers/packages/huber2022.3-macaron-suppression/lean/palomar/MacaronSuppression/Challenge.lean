module
public import Mathlib

/-! # Macaron suppression from shortest inter-taxon distances

The mathematical claims below concern a finite incidence-chart model. Cores
are indexed by K and can have different rooted split families. An atlas
specifies the true-edge inequalities and the intrinsic, single-node metric
test (the field LocalChart.isolated). The latter specializes the reduced split
criterion of Huber et al., Theorem 2. Endpoint witnesses give off-diagonal
arm additivity at a junction or an intrinsic pair of distinct nearby ports.
These assumptions describe the geometry, while the recovery functions use
only the taxon matrix and representative choices indexed by the measured
shores. The last theorem assumes the published reduced uniqueness criterion.
The paper relates these charts to label-preserving graph isomorphism classes. -/

@[expose] public section
namespace LevelTwo
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Matrix (X : Type*) := X → X → ℤ

def BridgeTest (d : Matrix X) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∉ A, ∀ w ∉ A,
    d x z + d y w = d x w + d y z ∧ d x y + d z w + 2 ≤ d x z + d y w

end LevelTwo

namespace Macaron
open Finset LevelTwo
section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ordered pairs of distinct branches other than the incoming branch. -/
def otherPairs (i : I) : Finset (I × I) :=
  univ.filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ p.2)

def excess (d : I → I → ℤ) (i : I) (p : I × I) : ℤ := d i p.1 + d i p.2 - d p.1 p.2

def limb2 (d : I → I → ℤ) (i : I) (room : (otherPairs i).Nonempty) : ℤ :=
  ((otherPairs i).image (excess d i)).min' (room.image _)
end

section
variable {X I : Type*} [DecidableEq X] [DecidableEq I]

def leafMatrix (d : Matrix I) (x y : I) := if x=y then 0 else d x y + 2

structure LocalChart (X : Type*) [DecidableEq X] (fam : Finset (Finset X))
    (C : Finset X) (D : Matrix X) where
  arity : ℕ
  parent : Fin arity
  block : Fin arity → Finset X
  parent_side : ∀ x, x∈block parent ↔ x∉C
  child : ∀ j, j≠parent → block j∈fam ∧ block j ⊂ C
  cover : ∀ x, ∃ j, x∈block j
  rep : Fin arity → X
  is_rep : ∀ j, rep j∈block j
  d : Matrix (Fin arity)
  arm : Fin arity → ℤ
  data : ∀ i j, i ≠ j → D (rep i) (rep j) = arm i + d i j + arm j
  triangle : ∀ x y z, d y z ≤ d x y + d x z
  symmetric : ∀ x y, d x y = d y x
  nonnegative : ∀ x y, 0 ≤ d x y
  isolated : ∀ P : Finset (Fin arity), P.Nonempty → (∃ i, i ∉ P) →
    BridgeTest (leafMatrix d) P →
    (∃ j, ∀ i, i∈P ↔ i=j) ∨ (∃ j, ∀ i, i∉P ↔ i=j)
end

namespace Recovery

/-- One observed taxon per branch at the selected endpoint of an edge. -/
structure Star (X : Type*) where
  degree : ℕ
  rep : Fin degree → X
  incoming : Fin degree
  room : (otherPairs incoming).Nonempty

/-- An observation uses one distance, one endpoint star, or a star at each end. -/
inductive Sample (X : Type*) where
  | single (x y : X)
  | pendant (s : Star X)
  | internal (l r : Star X)

def Star.twice {X : Type*} (s : Star X) (D : Matrix X) : ℤ :=
  limb2 (fun i j => D (s.rep i) (s.rep j)) s.incoming s.room

/-- Local geometric assumptions at an endpoint: off-diagonal arm additivity,
    and either a junction or two neighboring ports of an intrinsic metric. -/
def Star.Fits {X : Type*} (s : Star X) (D : Matrix X) (length : ℤ) : Prop :=
  ∃ (d : Matrix (Fin s.degree)) (arm : Fin s.degree → ℤ),
    (∀ i j, i ≠ j → D (s.rep i) (s.rep j) = arm i + d i j + arm j) ∧
    arm s.incoming = length ∧
    ((∀ i j, d i j = 0) ∨
    ((∀ i j, d i j ≤ d s.incoming i + d s.incoming j) ∧
      ∃ i j, i ≠ s.incoming ∧ j ≠ s.incoming ∧ i ≠ j ∧
        d s.incoming i ≤ 2 ∧ d s.incoming j ≤ 2 ∧ 1 ≤ d i j))

def Sample.Fits {X : Type*} (s : Sample X) (D : Matrix X) (t : ℕ) : Prop :=
  match s with
  | .single x y => D x y = 1+3*(t:ℤ)
  | .pendant q => q.Fits D (1+3*(t:ℤ))
  | .internal l r => ∃ a b : ℤ, l.Fits D (a+1+3*t) ∧ r.Fits D (b+1+3*t) ∧
      D (l.rep l.incoming) (r.rep r.incoming) = a+1+3*t+b

def Sample.count {X : Type*} (s : Sample X) (D : Matrix X) : ℤ :=
  match s with
  | .single x y => (D x y - 1) / 3
  | .pendant q => (q.twice D / 2 - 1) / 3
  | .internal l r => (l.twice D / 2 + r.twice D / 2 -
      D (l.rep l.incoming) (r.rep r.incoming) - 1) / 3

/-- A finite rooted split hierarchy with its junction/blob charts. The isolated
    field of each LocalChart is the reduced, single-node split criterion. -/
structure Atlas {X : Type*} [Fintype X] [DecidableEq X]
    (root : X) (F : Finset (Finset X)) (D : Matrix X) where
  symmetric : ∀ x y, D x y = D y x
  top : Finset.univ.erase root ∈ F
  trueEdges : ∀ e ∈ F, e.Nonempty ∧ root ∉ e ∧ BridgeTest D e
  nodes : ∀ c ∈ F, 1 < c.card → LocalChart X F c D

noncomputable def shores {X : Type*} [Fintype X] [DecidableEq X] (root : X)
    (D : Matrix X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter (fun e => e.Nonempty ∧ root ∉ e ∧ BridgeTest D e)

/-- Edge counts are extended by zero away from the label splits of the core. -/
structure Decoration {X : Type*} [DecidableEq X] {K : Type*}
    (family : K → Finset (Finset X)) where
  core : K
  runs : Finset X → ℕ
  outside : ∀ e, e ∉ family core → runs e = 0

def toll {X : Type*} [DecidableEq X] (F : Finset (Finset X))
    (t : Finset X → ℕ) (x y : X) : ℤ :=
  ∑ e ∈ F, if (x ∈ e) = (y ∈ e) then 0 else 3 * (t e : ℤ)

def distances {X K : Type*} [DecidableEq X] {family : K → Finset (Finset X)}
    (base : K → Matrix X) (p : Decoration family) : Matrix X :=
  fun x y => base p.core x y + toll (family p.core) p.runs x y

noncomputable def recoveredRuns {X : Type*} [Fintype X] [DecidableEq X]
    (root : X) (sites : Finset (Finset X) → Finset X → Sample X) (D : Matrix X) (e : Finset X) : ℕ :=
  if e ∈ shores root D then ((sites (shores root D) e).count D).toNat else 0
end Recovery
end Macaron

namespace MacaronChallenge
open LevelTwo Macaron Macaron.Recovery
variable {X K : Type*} [Fintype X] [DecidableEq X] {family : K → Finset (Finset X)}

/-- Recover the labelled edge shores, the entire nonnegative vector of macaron
counts, and the core matrix using the expanded taxon matrix. The endpoint stars
are selected by a fixed choice rule depending only on the family of shores. -/
theorem normalize_from_distances (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (p : Decoration family) (atlas : Atlas root (family p.core) (distances base p))
    (geometry : ∀ e ∈ family p.core, (sites (family p.core) e).Fits (distances base p) (p.runs e)) :
    let D := distances base p
    shores root D = family p.core ∧ recoveredRuns root sites D = p.runs ∧
      ∀ x y, D x y - toll (shores root D) (recoveredRuns root sites D) x y = base p.core x y := by
  sorry

/-- Projection to the core is a bijection of distance fibres. Its inverse keeps
all counts, even though the competitors start with potentially different shores. -/
theorem suppression_bijection (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (coreAtlas : ∀ k, Atlas root (family k) (base k))
    (atlas : ∀ p : Decoration family, Atlas root (family p.core) (distances base p))
    (geometry : ∀ p : Decoration family, ∀ e ∈ family p.core,
      (sites (family p.core) e).Fits (distances base p) (p.runs e))
    (p : Decoration family) :
    ∃ f : {q : Decoration family // distances base q = distances base p} ≃ {j : K // base j = base p.core},
      (∀ q, (f q).val = q.val.core) ∧ (∀ j, (f.symm j).val.runs = p.runs) := by
  sorry

/-- Given the reduced uniqueness characterization, the same obstruction
characterizes uniqueness after arbitrary nonnegative decorations. For binary
level-two graphs, the reduced criterion is Corollary 3 and Theorem 4 of Huber
et al.; the identification of graphs with these charts is supplied in the paper. -/
theorem reduced_obstruction_transfer (root : X) (base : K → LevelTwo.Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (coreAtlas : ∀ k, Atlas root (family k) (base k))
    (atlas : ∀ p : Decoration family, Atlas root (family p.core) (distances base p))
    (geometry : ∀ p : Decoration family, ∀ e ∈ family p.core,
      (sites (family p.core) e).Fits (distances base p) (p.runs e))
    (alt : K → Prop) (p : Decoration family)
    (reduced : (∀ j, base j = base p.core → j = p.core) ↔ ¬ alt p.core) :
    (∀ q : Decoration family, distances base q = distances base p → q = p) ↔ ¬ alt p.core := by
  sorry

end MacaronChallenge
