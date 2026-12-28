module
public import LimbDecoder
public import SplitTransfer

@[expose] public section
namespace Macaron
open Finset LevelTwo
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
