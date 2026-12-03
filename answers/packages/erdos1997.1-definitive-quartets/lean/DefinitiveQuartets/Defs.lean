module
public import Mathlib

@[expose] public section

namespace DefinitiveQuartets

inductive Program (Query Reply Tree : Type) where
  | done (tree : Tree)
  | ask (query : Query) (next : Reply → Program Query Reply Tree)

inductive Result (Query Tree : Type) where
  | incompatible
  | unique (tree : Tree)
  | ambiguous (query : Query)

variable {Instance Query Reply Tree : Type}

def Possible (trees : Set Tree) (view : Query → Tree → Reply) (q : Query) (r : Reply) : Prop :=
  ∃ t ∈ trees, view q t = r

@[simp] def Program.run (p : Program Query Reply Tree) (oracle : Query → Reply) : Tree :=
  match p with
  | .done tree => tree
  | .ask q next => (next (oracle q)).run oracle

def Program.Recovers (p : Program Query Reply Tree) (view : Query → Tree → Reply) : Prop :=
  ∀ t, p.run (fun q => view q t) = t

/-- A decision tree whose feasibility tests always use the original family of parents. -/
noncomputable def Program.scan (p : Program Query Reply Tree) (possible : Query → Reply → Prop) :
    Result Query Tree := by
  classical
  exact match p with
  | .done tree => .unique tree
  | .ask q next =>
    if h : ∃! r, possible q r then (next (Classical.choose h)).scan possible
    else if ¬ ∃ r, possible q r then .incompatible
    else .ambiguous q

/-- The value of a tagged single-extension oracle is a Boolean feasibility relation. -/
def AnswersFeasibility (family : Set Instance) (parents : Instance → Set Tree)
    (view : Query → Tree → Reply) (oracle : Instance → Query → Reply → Bool) : Prop :=
  ∀ i ∈ family, ∀ q r, oracle i q r = true ↔ Possible (parents i) view q r

def AnswersReconstruction (family : Set Instance) (parents : Instance → Set Tree)
    (decoder : Instance → Option Tree) : Prop :=
  ∀ i ∈ family, ∃ tree, parents i = {tree} ∧ decoder i = some tree

def encodeFromDecoder [DecidableEq Reply] (view : Query → Tree → Reply)
    (decoder : Instance → Option Tree) (i : Instance) (q : Query) (r : Reply) : Bool :=
  match decoder i with
  | none => false
  | some tree => decide (view q tree = r)

noncomputable def decodeFromOracle (strategy : Instance → Program Query Reply Tree)
    (oracle : Instance → Query → Reply → Bool) (i : Instance) : Option Tree :=
  match (strategy i).scan (fun q r => oracle i q r = true) with
  | .unique tree => some tree
  | .incompatible | .ambiguous _ => none

noncomputable def probability {Coin : Type} [Fintype Coin] (event : Coin → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter event).card : ℚ) / (Fintype.card Coin : ℚ)

end DefinitiveQuartets
