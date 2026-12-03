import Mathlib

namespace SQSStream

abbrev Edge (X : Type*) := Finset X

def edge {X : Type*} [DecidableEq X] (u v : X) : Edge X := {u, v}

def injectiveOnEdges {X : Type*} (rank : Edge X → ℕ) : Prop :=
  ∀ e f : Edge X, e.card = 2 → f.card = 2 → rank e = rank f → e = f

def monotoneOnEdges {X : Type*} (rank : Edge X → ℕ) (d : Edge X → ℝ) : Prop :=
  ∀ e f : Edge X, e.card = 2 → f.card = 2 → rank e ≤ rank f → d e ≤ d f

def EmitsAt {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (B : Finset X) (e : Edge X) : Prop :=
  B.card = 4 ∧ ∃ u v x y : X,
    e = edge u v ∧ B = {u, v, x, y} ∧
    rank (edge u x) < rank e ∧ rank (edge u y) < rank e ∧
    rank (edge v x) < rank e ∧ rank (edge v y) < rank e ∧
    rank (edge x y) < rank e

noncomputable def diameter {X : Type*} [DecidableEq X] (d : Edge X → ℝ)
    (B : Finset X) : WithBot ℝ :=
  (B.powersetCard 2).sup fun e => (d e : WithBot ℝ)

abbrev Batch (Q : Type*) := ℕ × List Q

def OrderedComplete {Q : Type*} (level : Q → ℕ) (batches : List (Batch Q)) : Prop :=
  batches.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ b ∈ batches, ∀ q ∈ b.2, level q = b.1) ∧
  (∀ q : Q, ∃ b ∈ batches, q ∈ b.2) ∧
  (batches.flatMap Prod.snd).Nodup

noncomputable def firstFailure {Q : Type*} [Fintype Q] {p : ℕ}
    (d : Q → ℕ) (agree : Fin p → Q → Bool) (i : Fin p) : WithTop ℕ := by
  classical
  exact (Finset.univ.filter fun q => agree i q = false).inf
    (fun q => (d q : WithTop ℕ))

def IsWinner {Q : Type*} [Fintype Q] {p : ℕ}
    (level : Q → ℕ) (agree : Fin p → Q → Bool) (i : Fin p) : Prop :=
  ∀ j : Fin p,
    firstFailure level agree j ≤ firstFailure level agree i ∧
    (firstFailure level agree j = firstFailure level agree i → i ≤ j)

def survivors {Q : Type*} {p : ℕ} (agree : Fin p → Q → Bool)
    (active : List (Fin p)) (qs : List Q) : List (Fin p) :=
  active.filter fun i => qs.all (agree i)

def sweep {Q : Type*} {p : ℕ} (agree : Fin p → Q → Bool) :
    List (Batch Q) → List (Fin p) → Option (Fin p)
  | _, [] => none
  | [], i :: _ => some i
  | _ :: _, [i] => some i
  | b :: bs, i :: j :: rest =>
    match survivors agree (i :: j :: rest) b.2 with
    | [] => some i
    | k :: ks => sweep agree bs (k :: ks)

end SQSStream
