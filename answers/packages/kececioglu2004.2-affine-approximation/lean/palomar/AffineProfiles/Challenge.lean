module

public import Mathlib

/-! Two fixed multiple alignments merge by horizontal, vertical, or diagonal moves.
After removing double spacers, each pair has exact affine gap costs.
These targets give the omission-of-start-charges ratio, both directions of the
weighted cut reduction, and the suffix property for computing exact gap starts. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace AffineProfiles

inductive Move | left | right | both
  deriving DecidableEq

inductive State | left | right | letter
  deriving DecidableEq

def leftStep : Move → ℕ
  | .left | .both => 1
  | .right => 0

def rightStep : Move → ℕ
  | .right | .both => 1
  | .left => 0

def endAt (steps : List Move) : ℕ × ℕ :=
  ((steps.map leftStep).sum, (steps.map rightStep).sum)

def suffix (W : ℕ) (steps : List Move) : List Move :=
  steps.drop (steps.length - W)

def pairColumns {α : Type*} :
    List Move → List (Option α) → List (Option α) → List (Option α × Option α)
  | [], _, _ => []
  | .left :: rest, a, b =>
    (a.headD none, none) :: pairColumns rest (a.drop 1) b
  | .right :: rest, a, b =>
    (none, b.headD none) :: pairColumns rest a (b.drop 1)
  | .both :: rest, a, b =>
    (a.headD none, b.headD none) :: pairColumns rest (a.drop 1) (b.drop 1)

structure Costs (α : Type*) where
  substitution : α → α → ℝ
  initiation : ℝ
  extension : ℝ

def Nonnegative {α : Type*} (costs : Costs α) : Prop :=
  0 ≤ costs.initiation ∧ 0 ≤ costs.extension ∧
    ∀ a b, 0 ≤ costs.substitution a b

noncomputable def pairCost {α : Type*} (costs : Costs α) :
    State → List (Option α × Option α) → ℝ
  | _, [] => 0
  | before, (none, none) :: rest =>
    pairCost costs before rest
  | _, (some a, some b) :: rest =>
    costs.substitution a b + pairCost costs .letter rest
  | before, (some _, none) :: rest =>
    costs.extension + (if before = .left then 0 else costs.initiation) +
      pairCost costs .left rest
  | before, (none, some _) :: rest =>
    costs.extension + (if before = .right then 0 else costs.initiation) +
      pairCost costs .right rest

def longestGap {α : Type*} (row : List (Option α)) : ℕ :=
  (row.foldl (fun (now, best) x =>
    match x with
    | none => (now + 1, max best (now + 1))
    | some _ => (0, best)) (0, 0)).2

structure Profiles (α : Type*) (ι κ : Type*) where
  widthA : ℕ
  widthB : ℕ
  left : ι → List (Option α)
  right : κ → List (Option α)
  weight : ι → κ → ℝ

def CorrectWidths {α ι κ : Type*} (P : Profiles α ι κ) : Prop :=
  (∀ i, (P.left i).length = P.widthA) ∧ (∀ j, (P.right j).length = P.widthB)

noncomputable def score {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Profiles α ι κ) (costs : Costs α) (steps : List Move) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    P.weight i j * pairCost costs .letter (pairColumns steps (P.left i) (P.right j))

noncomputable def constantCosts : Costs (Fin 2) :=
  {substitution := fun a b => if a = b then 0 else 1, initiation := 2, extension := 1}

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def SimpleWithoutIsolates {n : ℕ} (edges : Edges n) : Prop :=
  edges.Nonempty ∧ (∀ e ∈ edges, e.1 < e.2) ∧
    ∀ v : Fin n, ∃ e ∈ edges, e.1 = v ∨ e.2 = v

noncomputable def graphProfiles {n : ℕ} (edges : Edges n) :
    Profiles (Fin 2) (Option edges) (Option edges) := by
  classical
  exact
    { widthA := 2*n
      widthB := 3*n
      left := fun tag => List.ofFn (fun i : Fin (2*n) =>
        match tag with
        | none => if i.val % 2 = 0 then some 0 else none
        | some e => if i.val % 2 = 1 ∧ (i.val / 2 = e.val.1.val ∨ i.val / 2 = e.val.2.val)
                    then some 1 else none)
      right := fun tag => List.ofFn (fun i : Fin (3*n) =>
        match tag with
        | none => if i.val % 3 = 0 then some 0 else none
        | some e =>
          if i.val / 3 = e.val.1.val then (if i.val % 3 = 1 then some 1 else some 0)
          else if i.val / 3 = e.val.2.val then
            (if i.val % 3 = 0 then none else if i.val % 3 = 1 then some 1 else some 0)
          else none)
      weight := fun a b =>
        match a, b with
        | none, none => 2 * edges.card
        | some u, some v => if u = v then 1 else 0
        | _, _ => 0 }

def cutValue {n : ℕ} (edges : Edges n) (cut : Fin n → Bool) : ℕ :=
  (edges.filter fun e => cut e.1 ≠ cut e.2).card

def cutPath {n : ℕ} (cut : Fin n → Bool) : List Move :=
  (List.finRange n).flatMap (fun v =>
    if cut v then [.both, .right, .both] else [.both, .both, .right])

end AffineProfiles
-- END SHARED DEFINITIONS

namespace AffineProfilesChallenge

open AffineProfiles

theorem extension_approx {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Profiles α ι κ) (costs : Costs α) (hP : CorrectWidths P)
    (hnonnegative : Nonnegative costs) («hλ» : 0 < costs.extension)
    (hw : ∀ i j, 0 ≤ P.weight i j) (x : List Move)
    (hx : endAt x = (P.widthA, P.widthB))
    (best : ∀ z, endAt z = (P.widthA, P.widthB) →
      score P {costs with initiation := 0} x ≤ score P {costs with initiation := 0} z)
    (y : List Move) (hy : endAt y = (P.widthA, P.widthB)) :
    costs.extension * score P costs x ≤
      (costs.extension + costs.initiation) * score P costs y := by
  sorry

theorem cut_cost {n : ℕ} (edges : Edges n) (h : SimpleWithoutIsolates edges)
    (cut : Fin n → Bool) :
    endAt (cutPath cut) = (2*n, 3*n) ∧
      score (graphProfiles edges) constantCosts (cutPath cut) =
        9 * (edges.card : ℝ) - (cutValue edges cut : ℝ) := by
  sorry

theorem cut_recovery {n : ℕ} (edges : Edges n) (h : SimpleWithoutIsolates edges)
    (steps : List Move) (valid : endAt steps = (2*n, 3*n)) :
    ∃ cut : Fin n → Bool,
      score (graphProfiles edges) constantCosts (cutPath cut) ≤
        score (graphProfiles edges) constantCosts steps := by
  sorry

theorem suffix_sufficient {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Profiles α ι κ) (hP : CorrectWidths P) (costs : Costs α)
    (W : ℕ) (hW : ∀ i j, P.weight i j ≠ 0 →
      longestGap (P.left i) + longestGap (P.right j) < W)
    (x y : List Move) (move : Move) (same : endAt x = endAt y)
    (hist : suffix W x = suffix W y)
    (bounds : (endAt (x ++ [move])).1 ≤ P.widthA ∧
      (endAt (x ++ [move])).2 ≤ P.widthB) :
    score P costs (x ++ [move]) - score P costs x =
      score P costs (y ++ [move]) - score P costs y := by
  sorry

end AffineProfilesChallenge
