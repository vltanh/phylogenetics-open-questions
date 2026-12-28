import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs


-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace MultiParent

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

inductive Tip (I : Type*) (C : Finset I) where
  | root
  | hybrid
  | anchor (i : I)
  | witness (i : {i // i ∈ C})
  deriving DecidableEq

@[ext]
structure Parameters (I : Type*) (C : Finset I) where
  trunk : ℝ
  child : ℝ
  arm : I → ℝ
  anchor : I → ℝ
  witness : {i // i ∈ C} → ℝ
  prob : I → ℝ

def Valid {C : Finset I} (P : Parameters I C) : Prop :=
  0 < P.trunk ∧ 0 < P.child ∧ (∀ i, 0 < P.arm i) ∧
  (∀ i, 0 < P.anchor i) ∧ (∀ i, 0 < P.witness i) ∧
  (∀ i, 0 < P.prob i) ∧ ∑ i, P.prob i = 1

def displayedDistance {C : Finset I} (P : Parameters I C) (chosen : I) :
    Tip I C → Tip I C → ℝ
  | .root, .root => 0
  | .hybrid, .hybrid => 0
  | .root, .hybrid | .hybrid, .root => P.trunk + P.arm chosen + P.child
  | .root, .anchor i | .anchor i, .root => P.trunk + P.arm i + P.anchor i
  | .root, .witness i | .witness i, .root => P.trunk + P.arm i + P.witness i
  | .hybrid, .anchor i | .anchor i, .hybrid =>
      P.child + P.anchor i + if chosen = i then 0 else P.arm chosen + P.arm i
  | .hybrid, .witness i | .witness i, .hybrid =>
      P.child + P.witness i + if chosen = i then 0 else P.arm chosen + P.arm i
  | .anchor i, .anchor j =>
      if i = j then 0 else P.arm i + P.anchor i + P.arm j + P.anchor j
  | .anchor i, .witness j =>
      if i = j then P.anchor i + P.witness j
      else P.arm i + P.anchor i + P.arm j + P.witness j
  | .witness i, .anchor j =>
      if j = i then P.anchor j + P.witness i
      else P.arm j + P.anchor j + P.arm i + P.witness i
  | .witness i, .witness j =>
      if i = j then 0 else P.arm i + P.witness i + P.arm j + P.witness j

def distance {C : Finset I} (P : Parameters I C) (x y : Tip I C) : ℝ :=
  ∑ chosen, P.prob chosen * displayedDistance P chosen x y

def SameDistances {C : Finset I} (P Q : Parameters I C) : Prop :=
  ∀ x y, distance P x y = distance Q x y

def total {C : Finset I} (P : Parameters I C) (i : I) : ℝ :=
  P.arm i + P.anchor i

def mass {C : Finset I} (P : Parameters I C) (i : I) : ℝ :=
  P.prob i * P.arm i

@[ext]
structure Summary (I : Type*) (C : Finset I) where
  trunk : ℝ
  child : ℝ
  total : I → ℝ
  mass : I → ℝ
  markedArm : {i // i ∈ C} → ℝ
  witness : {i // i ∈ C} → ℝ

def summary {C : Finset I} (P : Parameters I C) : Summary I C :=
  ⟨P.trunk, P.child, total P, mass P, (fun i => P.arm i), P.witness⟩

def summaryDistance {C : Finset I} (S : Summary I C) : Tip I C → Tip I C → ℝ
  | .root, .root => 0
  | .hybrid, .hybrid => 0
  | .root, .hybrid | .hybrid, .root => S.trunk + S.child + ∑ i, S.mass i
  | .root, .anchor i | .anchor i, .root => S.trunk + S.total i
  | .root, .witness i | .witness i, .root => S.trunk + S.markedArm i + S.witness i
  | .hybrid, .anchor i | .anchor i, .hybrid =>
      S.child + (∑ j, S.mass j) + S.total i - 2 * S.mass i
  | .hybrid, .witness i | .witness i, .hybrid =>
      S.child + (∑ j, S.mass j) + S.markedArm i + S.witness i - 2 * S.mass i
  | .anchor i, .anchor j => if i = j then 0 else S.total i + S.total j
  | .anchor i, .witness j =>
      if i = j then S.total i - S.markedArm j + S.witness j
      else S.total i + S.markedArm j + S.witness j
  | .witness i, .anchor j =>
      if j = i then S.total j - S.markedArm i + S.witness i
      else S.total j + S.markedArm i + S.witness i
  | .witness i, .witness j =>
      if i = j then 0 else S.markedArm i + S.witness i + S.markedArm j + S.witness j

def ProbabilityFiber {C : Finset I} (P : Parameters I C) (q : I → ℝ) : Prop :=
  (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧ (∀ i ∈ C, q i = P.prob i) ∧
    ∀ i, mass P i < q i * total P i

def reparameterize {C : Finset I} (P : Parameters I C) (q : I → ℝ) : Parameters I C :=
  ⟨P.trunk, P.child, (fun i => mass P i / q i),
    (fun i => total P i - mass P i / q i), P.witness, q⟩

def Identifiable {C : Finset I} (P : Parameters I C) : Prop :=
  ∀ Q, Valid Q → SameDistances P Q → P = Q

def shift (p : I → ℝ) (i j : I) (δ : ℝ) (k : I) : ℝ :=
  p k + (if k = i then δ else 0) - (if k = j then δ else 0)

/-- Arbitrary upstream distances, with one private anchor per attachment point.
The diagonal of `cross` is required to vanish by the reconstruction theorems. -/
@[ext]
structure AttachmentParameters (I : Type*) where
  depth : I → ℝ
  cross : I → I → ℝ
  pendant : I → ℝ
  child : ℝ

@[ext]
structure AttachmentData (I : Type*) where
  rootAnchor : I → ℝ
  rootHybrid : ℝ
  anchorPair : I → I → ℝ
  hybridAnchor : I → ℝ

def attachmentData (p : I → ℝ) (M : AttachmentParameters I) : AttachmentData I :=
  ⟨(fun i => M.depth i + M.pendant i), M.child + ∑ i, p i * M.depth i,
    (fun i j => if i = j then 0 else M.pendant i + M.cross i j + M.pendant j),
    (fun i => M.child + M.pendant i + ∑ j, p j * M.cross i j)⟩

def recoverPendant (p : I → ℝ) (D : AttachmentData I) (i : I) : ℝ :=
  (D.hybridAnchor i - (∑ j, p j * D.anchorPair i j) - D.rootHybrid +
    ∑ j, p j * D.rootAnchor j) / (2 * p i)

def recoverAttachmentChild (p : I → ℝ) (D : AttachmentData I) : ℝ :=
  D.rootHybrid - (∑ i, p i * D.rootAnchor i) + ∑ i, p i * recoverPendant p D i

end MultiParent
-- END SHARED DEFINITIONS

namespace MultiParentChallenge
open MultiParent
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] {C : Finset I}

theorem scaffold_pendant_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) (i : I) :
    recoverPendant p (attachmentData p M) i = M.pendant i := by
  sorry

theorem scaffold_child_inverse (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M : AttachmentParameters I)
    (hd : ∀ i, M.cross i i = 0) :
    recoverAttachmentChild p (attachmentData p M) = M.child := by
  sorry

theorem scaffold_identifiable (p : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, p i ≠ 0) (M N : AttachmentParameters I)
    (hM : ∀ i, M.cross i i = 0) (hN : ∀ i, N.cross i i = 0)
    (hD : attachmentData p M = attachmentData p N) : M = N := by
  sorry

theorem sameDistances_iff_summary_eq [Nontrivial I] (P Q : Parameters I C)
    (hp : ∑ i, P.prob i = 1) (hq : ∑ i, Q.prob i = 1) :
    SameDistances P Q ↔ summary P = summary Q := by
  sorry

theorem complete_fiber [Nontrivial I] (P : Parameters I C) (hP : Valid P)
    (Q : Parameters I C) :
    (Valid Q ∧ SameDistances P Q) ↔
      (ProbabilityFiber P Q.prob ∧ Q = reparameterize P Q.prob) := by
  sorry

theorem identifiable_iff_sampling [Nontrivial I] (P : Parameters I C) (hP : Valid P) :
    Identifiable P ↔ (Finset.univ \ C).card ≤ 1 := by
  sorry

end MultiParentChallenge
