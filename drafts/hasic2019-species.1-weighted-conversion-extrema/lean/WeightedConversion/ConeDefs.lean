import WeightedConversion.Defs

/-! Concrete syntax for the general weighted LCA-normalization argument.
No normalization or reachability proposition is assumed in these definitions.
-/

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

/-- Label-preserving isomorphism of unordered observed gene trees. -/
inductive Iso : Tree α → Tree α → Prop
  | leaf (a : α) : Iso (.leaf a) (.leaf a)
  | fork {A B C D : Tree α} : Iso A C → Iso B D → Iso (.fork A B) (.fork C D)
  | crossed {A B C D : Tree α} : Iso A D → Iso B C → Iso (.fork A B) (.fork C D)

def OptionIso : Option (Tree α) → Option (Tree α) → Prop
  | none, none => True
  | some A, some B => Iso A B
  | _, _ => False

/-- Which daughters of the current species cell contain observed genes.
At a terminal species, an observed gene occupies both formal bits. -/
def cover : {S : Tree α} → History S → Bool × Bool
  | _, .loss _ => (false, false)
  | _, .tip _ => (true, true)
  | _, .dup R Q => ((cover R).1 || (cover Q).1, (cover R).2 || (cover Q).2)
  | _, .split R Q => (R.project.isSome, Q.project.isSome)

def spans {S : Tree α} (R : History S) : Prop :=
  (cover R).1 = true ∧ (cover R).2 = true

/-- Exactly the local form of an LCA-mapped loss-extension: every surviving
duplication has two observed daughters, and a daughter already spans its
species cell. Pure lost subtrees may still have arbitrary speciations. -/
def Normal : {S : Tree α} → History S → Prop
  | _, .loss _ => True
  | _, .tip _ => True
  | _, .split R Q => Normal R ∧ Normal Q
  | _, .dup R Q => Normal R ∧ Normal Q ∧ R.project ≠ none ∧ Q.project ≠ none ∧
      (spans R ∨ spans Q)

def mass {S : Tree α} (R : History S) : ℕ := (R.dups.map Tree.size).sum

/-- One typed hole. The first index is the containing species cell; the
second is the cell at which the hole must be filled. -/
inductive Context : Tree α → Tree α → Type _
  | hole (S : Tree α) : Context S S
  | dupL {S T : Tree α} : Context S T → History S → Context S T
  | dupR {S T : Tree α} : History S → Context S T → Context S T
  | splitL {A B T : Tree α} : Context A T → History B → Context (.fork A B) T
  | splitR {A B T : Tree α} : History A → Context B T → Context (.fork A B) T

namespace Context

def fill : {S T : Tree α} → Context S T → History T → History S
  | _, _, .hole _, R => R
  | _, _, .dupL K Q, R => .dup (fill K R) Q
  | _, _, .dupR Q K, R => .dup Q (fill K R)
  | _, _, .splitL K Q, R => .split (fill K R) Q
  | _, _, .splitR Q K, R => .split Q (fill K R)

def dups : {S T : Tree α} → Context S T → Multiset (Tree α)
  | _, _, .hole _ => 0
  | S, _, .dupL K Q => {S} + dups K + Q.dups
  | S, _, .dupR Q K => {S} + Q.dups + dups K
  | _, _, .splitL K Q => dups K + Q.dups
  | _, _, .splitR Q K => Q.dups + dups K

def losses : {S T : Tree α} → Context S T → Multiset (Tree α)
  | _, _, .hole _ => 0
  | _, _, .dupL K Q => losses K + Q.losses
  | _, _, .dupR Q K => Q.losses + losses K
  | _, _, .splitL K Q => losses K + Q.losses
  | _, _, .splitR Q K => Q.losses + losses K

def project : {S T : Tree α} → Context S T → Option (Tree α) → Option (Tree α)
  | _, _, .hole _, p => p
  | _, _, .dupL K Q, p => merge (project K p) Q.project
  | _, _, .dupR Q K, p => merge Q.project (project K p)
  | _, _, .splitL K Q, p => merge (project K p) Q.project
  | _, _, .splitR Q K, p => merge Q.project (project K p)

end Context

/-- The coordinates simultaneously reduced by normalization. Under c≥d the
weighted cost is d·D + l·(L−C) + (c−d)·C, with nonnegative coefficients. -/
def Dominates {S : Tree α} {R Q : History S} (P : Pairing R) (J : Pairing Q) : Prop :=
  Q.D ≤ R.D ∧ Q.L - J.C ≤ R.L - P.C ∧ J.C ≤ P.C

def Improves {S : Tree α} {R : History S} (P : Pairing R) : Prop :=
  ∃ Q : History S, ∃ J : Pairing Q,
    OptionIso R.project Q.project ∧ mass Q < mass R ∧ Dominates P J

/-- The literal descendant species cells of a rooted species tree. -/
inductive Below : Tree α → Tree α → Prop
  | here (S : Tree α) : Below S S
  | left {T A B : Tree α} : Below T A → Below T (.fork A B)
  | right {T A B : Tree α} : Below T B → Below T (.fork A B)

/-- A species cell is the LCA of a nonempty observed taxon set precisely when
it contains that set and no strict descendant cell contains it. -/
def IsLca (S : Tree α) (X : Finset α) : Prop :=
  X.Nonempty ∧ X ⊆ S.labels ∧ ∀ T, Below T S → X ⊆ T.labels → T = S

/-- Native branching nodes are mapped to their LCA. A duplication has two
surviving children and at least one child's LCA equals its own cell. Hidden
speciations and arbitrary extinct speciation subtrees are left unrestricted. -/
def LcaMapped : {S : Tree α} → History S → Prop
  | _, .loss _ => True
  | _, .tip _ => True
  | S, .dup R Q => LcaMapped R ∧ LcaMapped Q ∧ R.project ≠ none ∧ Q.project ≠ none ∧
      IsLca S (optionLabels (merge R.project Q.project)) ∧
      (IsLca S (optionLabels R.project) ∨ IsLca S (optionLabels Q.project))
  | .fork A B, .split R Q => LcaMapped R ∧ LcaMapped Q ∧
      (R.project ≠ none → Q.project ≠ none →
        IsLca (.fork A B) (optionLabels (merge R.project Q.project)))

/-- Uniform existence of an optimal LCA-mapped loss-extension over arbitrary
species-labelled observed gene topologies, with all finite histories allowed. -/
def UniformLca (d l c : ℝ) : Prop :=
  ∀ S : Tree ℕ, S.unique → ∀ R : History S, R.project ≠ none → ∀ P : Pairing R,
    ∃ Q : History S, ∃ J : Pairing Q,
      LcaMapped Q ∧ OptionIso R.project Q.project ∧ J.cost d l c ≤ P.cost d l c

def observedSize : Option (Tree α) → ℕ
  | none => 0
  | some G => G.size

def liveBit : Option (Tree α) → ℕ
  | none => 0
  | some _ => 1

def GeneralCosts (S : Tree α) (G : Tree α) (d l c : ℝ) : Set ℝ :=
  {v | ∃ R : History S, OptionIso R.project (some G) ∧
    ∃ P : Pairing R, v = P.cost d l c}

def NormalCosts (S : Tree α) (G : Tree α) (d l c : ℝ) : Set ℝ :=
  {v | ∃ R : History S, Normal R ∧ OptionIso R.project (some G) ∧
    ∃ P : Pairing R, v = P.cost d l c}

/-- Every valid observed input has an attained globally optimal LCA mapping. -/
def UniversalLcaOptimum (d l c : ℝ) : Prop :=
  ∀ S : Tree ℕ, S.unique → ∀ G : Tree ℕ, G.labels ⊆ S.labels →
    ∃ Q : History S, ∃ J : Pairing Q,
      LcaMapped Q ∧ OptionIso Q.project (some G) ∧
      IsLeast (GeneralCosts S G d l c) (J.cost d l c)

end Cone
end WeightedConversion
