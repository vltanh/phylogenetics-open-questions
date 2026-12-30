module

public import CubeHMM.Defs

@[expose] public section

namespace CubeHMM

noncomputable section

/-- A site applies a stochastic transition and a nonnegative emission.
The beam selects sources before this step. The likelihood ignores the selection. -/
structure Frame (X : Type*) [Fintype X] where
  move : X → X → ℝ
  emit : X → ℝ
  active : Finset X
  lo : ℝ
  hi : ℝ
  move_nonneg : ∀ x y, 0 ≤ move x y
  stochastic : ∀ x, ∑ y, move x y = 1
  lo_nonneg : 0 ≤ lo
  hi_nonneg : 0 ≤ hi
  range : ∀ y, lo ≤ emit y ∧ emit y ≤ hi

variable {X : Type*} [Fintype X]

/-- Exact forward update. -/
def advance (a : Frame X) (p : X → ℝ) (y : X) : ℝ :=
  (∑ x, p x * a.move x y) * a.emit y

def full : List (Frame X) → (X → ℝ) → ℝ
  | [], p => ∑ x, p x
  | a :: r, p => full r (advance a p)

def envelope (c : Frame X → ℝ) (r : List (Frame X)) : ℝ := (r.map c).prod

/-- A path gives the state before the initial transition and the destinations. -/
def pathWeight : List (Frame X) → (X → ℝ) → X → List X → ℝ
  | [], p, x, [] => p x
  | a :: r, p, x, y :: ys =>
      pathWeight r (fun z => p x * a.move x z * a.emit z) y ys
  | _, _, _, _ => 0

def survives : List (Frame X) → X → List X → Prop
  | [], _, ys => ys = []
  | a :: r, x, y :: ys => x ∈ a.active ∧ survives r y ys
  | _ :: _, _, [] => False

variable [DecidableEq X]

def restrictMass (A : Finset X) (p : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then p x else 0

/-- Before advancing, charge the mass removed from the beam against a suffix envelope. -/
def estimate (c : Frame X → ℝ) : List (Frame X) → (X → ℝ) → ℝ
  | [], p => ∑ x, p x
  | a :: r, p =>
      ((∑ x, p x) - ∑ x, restrictMass a.active p x) * envelope c (a :: r) +
        estimate c r (advance a (restrictMass a.active p))

/-- Zero charge counts just the paths that remain in the beam. -/
def retained (r : List (Frame X)) (p : X → ℝ) : ℝ :=
  estimate (fun _ => 0) r p

omit [Fintype X] in
def frontier (A : Finset X) (edge : X → Finset X) : Finset X :=
  A.biUnion edge

def nextCodes {I : Type*} [Fintype I] [DecidableEq I] (x : Cube I) : Finset (Cube I) :=
  insert x (Finset.univ.image fun i => flip i x)

end


/-- All lists of destinations of the prescribed length. -/
def walks {Y : Type*} [Fintype Y] [DecidableEq Y] : ℕ → Finset (List Y)
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun y => (walks n).image (y :: ·)

open scoped Classical in
noncomputable def maskPath {Y : Type*} [Fintype Y] (cut : Bool)
    (r : List (Frame Y)) (p : Y → ℝ) (x : Y) (xs : List Y) : ℝ :=
  if cut = false ∨ survives r x xs then pathWeight r p x xs else 0


/-- Unnormalized path statistic on the full law or the surviving paths. -/
noncomputable def statistic {X : Type*} [Fintype X] [DecidableEq X] (cut : Bool) (g : X → List X → ℝ)
    (r : List (Frame X)) (p : X → ℝ) : ℝ :=
  ∑ x, ∑ xs ∈ walks r.length, maskPath cut r p x xs * g x xs


/-- Equality of labels obtained by pairing the previous label with its flipped neighbor. -/
def refinesAlong {I A : Type*} [DecidableEq I] (E : Cube I → A) :
    List I → Cube I → Cube I → Prop
  | [], x, y => E x = E y
  | i :: r, x, y =>
      refinesAlong E r x y ∧ refinesAlong E r (flip i x) (flip i y)


/-- Sum the masses of all states with the given label. -/
noncomputable def lump {Y Q : Type*} [Fintype Y] [DecidableEq Q]
    (q : Y → Q) (p : Y → ℝ) (c : Q) : ℝ :=
  ∑ x, if q x = c then p x else 0

/-- An emission-compatible strong lumping of a site. -/
def compatibleSite {Y Q : Type*} [Fintype Y] [Fintype Q] [DecidableEq Q]
    (q : Y → Q) (a : Frame Y) (b : Frame Q) : Prop :=
  (∀ x, a.emit x = b.emit (q x)) ∧ ∀ x, lump q (a.move x) = b.move (q x)


/-- The event row over the real numbers, before imposing stochasticity. -/
noncomputable def realRow {J Y : Type*} [Fintype J] [DecidableEq Y]
    (F : J → Y → Y) (w : J → ℝ) (x y : Y) : ℝ :=
  (if x = y then 1 - ∑ j, w j else 0) +
    ∑ j, if F j x = y then w j else 0


/-- A phylogenetic backbone whose terminal subtrees supply state-dependent messages. -/
inductive Backbone (I S : Type*) where
  | tip : I → Backbone I S
  | join : (S → S → ℝ) → (S → S → ℝ) → Backbone I S → Backbone I S → Backbone I S

def nonnegativeTree {I S : Type*} : Backbone I S → Prop
  | .tip _ => True
  | .join A B l r => (∀ s t, 0 ≤ A s t) ∧ (∀ s t, 0 ≤ B s t) ∧
      nonnegativeTree l ∧ nonnegativeTree r

noncomputable def prune {I S : Type*} [Fintype S] (f : I → S → ℝ) :
    Backbone I S → S → ℝ
  | .tip i, s => f i s
  | .join A B l r, s =>
      (∑ t, A s t * prune f l t) * (∑ t, B s t * prune f r t)

noncomputable def rootScore {I S : Type*} [Fintype S] (w : S → ℝ)
    (T : Backbone I S) (f : I → S → ℝ) : ℝ :=
  ∑ s, w s * prune f T s

end CubeHMM
