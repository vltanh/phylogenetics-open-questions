import Mathlib

set_option autoImplicit false

namespace LocalPIP

open scoped BigOperators

structure Edge (S : Type*) where
  survive : ℝ
  substitution : S → S → ℝ

structure Message (S : Type*) where
  alive : S → ℝ
  absent : Bool
  intensity : ℝ

noncomputable def avg {S : Type*} [Fintype S] (π f : S → ℝ) : ℝ :=
  ∑ a, π a * f a

noncomputable def gapIndicator (b : Bool) : ℝ :=
  if b then 1 else 0

noncomputable def transport {S : Type*} [Fintype S] (edge : Edge S)
    (message : Message S) (a : S) : ℝ :=
  edge.survive * (∑ b, edge.substitution a b * message.alive b) +
    (1 - edge.survive) * gapIndicator message.absent

noncomputable def combine {S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (left : Edge S) (f : Message S) (right : Edge S) (g : Message S) : Message S where
  alive := fun a => transport left f a * transport right g a
  absent := f.absent && g.absent
  intensity :=
    let l := (1 - left.survive) / μ
    let r := (1 - right.survive) / μ
    match f.absent, g.absent with
    | true, true => f.intensity + l * (1 - avg π f.alive) +
        g.intensity + r * (1 - avg π g.alive)
    | false, true => f.intensity + l * avg π f.alive
    | true, false => g.intensity + r * avg π g.alive
    | false, false => 0

inductive Tree (L S : Type*) where
  | leaf (label : L)
  | node (leftEdge : Edge S) (left : Tree L S)
      (rightEdge : Edge S) (right : Tree L S)

def graft {L L' S : Type*} (arms : L → Tree L' S) : Tree L S → Tree L' S
  | .leaf label => arms label
  | .node es l et r => .node es (graft arms l) et (graft arms r)

noncomputable def evaluate {L S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (leafMessage : L → Message S) : Tree L S → Message S
  | .leaf label => leafMessage label
  | .node es l et r => combine π μ es (evaluate π μ leafMessage l) et (evaluate π μ leafMessage r)

noncomputable def rootContribution {S : Type*} [Fintype S] (π : S → ℝ) (μ : ℝ)
    (f : Message S) : ℝ :=
  f.intensity + (if f.absent then 1 - avg π f.alive else avg π f.alive) / μ

noncomputable def edgeContribution {S : Type*} [Fintype S] (π : S → ℝ)
    (es : Edge S) (f g : Message S) : ℝ :=
  es.survive * (∑ a, ∑ b, π a * es.substitution a b * f.alive a * g.alive b) +
    (1 - es.survive) * (gapIndicator g.absent * avg π f.alive +
      gapIndicator f.absent * avg π g.alive)

noncomputable def poisson («λ» A : ℝ) (m : ℕ) (product : ℝ) : ℝ :=
  Real.exp (-«λ» * A) * «λ»^m * product / (m.factorial : ℝ)

noncomputable def phi (m : ℕ) : ℝ :=
  Real.exp (-(m : ℝ)) * (m : ℝ)^m / (m.factorial : ℝ)

abbrev Positions := Fin 4 → ℕ
abbrev Mask := Finset (Fin 4)

def advance (p : Positions) (mask : Mask) : Positions :=
  fun i => p i + if i ∈ mask then 1 else 0

def endAt (start : Positions) (moves : List Mask) : Positions :=
  moves.foldl advance start

def Uses (targets : Positions) (moves : List Mask) : Prop :=
  (∀ mask ∈ moves, mask.Nonempty) ∧ endAt (fun _ => 0) moves = targets

noncomputable def minimum (targets : Positions) : ℕ :=
  Finset.univ.sup targets

def maximum (targets : Positions) : ℕ :=
  ∑ i, targets i

noncomputable def allWords : ℕ → Finset (List Mask)
  | 0 => {[]}
  | n+1 => ((Finset.univ : Finset Mask).erase ∅).biUnion
      (fun mask => (allWords n).image (List.cons mask))

noncomputable def scorePath (step : Positions → Mask → ℝ) (start : Positions) :
    List Mask → ℝ
  | [] => 1
  | a :: rest => step (advance start a) a * scorePath step (advance start a) rest

noncomputable def zeroMax (values : Finset ℝ) : ℝ :=
  (insert 0 values).max' (Finset.insert_nonempty _ _)

noncomputable def exactWidth (step : Positions → Mask → ℝ)
    (src dst : Positions) (width : ℕ) : ℝ :=
  zeroMax (((allWords width).filter (fun p => endAt src p = dst)).image (scorePath step src))

structure Candidate (X : Type*) where
  width : X → ℕ
  product : X → ℝ

noncomputable def localValue {X : Type*} (c : Candidate X) (x : X) : ℝ :=
  c.product x * phi (c.width x)

def ValidPanel {X : Type*} (panel : Finset X) (c : Candidate X) (l u : ℕ) : Prop :=
  0 < l ∧ ∀ x ∈ panel, l ≤ c.width x ∧ c.width x ≤ u ∧ 0 ≤ c.product x

end LocalPIP
