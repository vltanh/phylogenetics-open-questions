import Mathlib

set_option autoImplicit false

namespace AnchorCutsChallenge

open scoped BigOperators

abbrev PairIndex (n : ℕ) := Fin n × Fin n
abbrev Costs (n : ℕ) := PairIndex n → ℤ
abbrev Mask (n : ℕ) := Fin n → Bool
abbrev PairMask := Bool × Bool

def pairs (n : ℕ) : Finset (PairIndex n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def pairCharge (substitution openLeft openRight extendLeft extendRight : ℤ)
    (previous current : PairMask) : ℤ :=
  if current = (true, true) then substitution
  else if current = (true, false) then
    extendLeft + if previous = current then 0 else openLeft
  else if current = (false, true) then
    extendRight + if previous = current then 0 else openRight
  else 0

structure Column (n : ℕ) where
  active : Mask n
  substitution : Costs n

def pairMask {n : ℕ} (active : Mask n) (ij : PairIndex n) : PairMask :=
  (active ij.1, active ij.2)

noncomputable def columnCost {n : ℕ} (opening extension : Costs n)
    (previous : Mask n) (column : Column n) : ℤ :=
  (pairs n).sum fun ij =>
    pairCharge (column.substitution ij) (opening ij) (opening (ij.2, ij.1))
      (extension ij) (extension (ij.2, ij.1))
      (pairMask previous ij) (pairMask column.active ij)

noncomputable def pathCost {n : ℕ} (opening extension : Costs n) :
    Mask n → List (Column n) → ℤ
  | _, [] => 0
  | prev, c :: cs => columnCost opening extension prev c + pathCost opening extension c.active cs

def Nontrivial {n : ℕ} {G : Type*} (group : Fin n → G) : Prop :=
  ∃ i j, group i ≠ group j

noncomputable def partitionCost {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (rows : Finset (Fin n)) : ℤ :=
  (pairs n).sum fun ij =>
    if ij.1 ∈ rows ∧ ij.2 ∈ rows then
      if group ij.1 = group ij.2 then require ij else avoid ij
    else 0

noncomputable def internalCost {n : ℕ} (w : Costs n) (rows : Finset (Fin n)) : ℤ :=
  (pairs n).sum fun ij => if ij.1 ∈ rows ∧ ij.2 ∈ rows then w ij else 0

noncomputable def CutLower {n : ℕ} (avoid : Costs n) (lower : ℤ) : Prop :=
  ∀ group : Fin n → Bool, Nontrivial group →
    lower ≤ partitionCost avoid (fun _ => 0) group Finset.univ

def singletonAvoid (ij : PairIndex 4) : ℤ :=
  if ij.2.val = 3 then 1
  else if (ij.1.val = 0 ∧ ij.2.val = 1) ∨ (ij.1.val = 1 ∧ ij.2.val = 2) then 20
  else 0

def singletonRequire (ij : PairIndex 4) : ℤ :=
  if ij.1.val = 0 ∧ ij.2.val = 2 then 4 else 0


open scoped BigOperators

noncomputable section

theorem eraseProjectedReset (s oLeft oRight eLeft eRight : ℤ) (p q : PairMask)
    (hLeft : 0 ≤ oLeft) (hRight : 0 ≤ oRight) :
    pairCharge s oLeft oRight eLeft eRight p q ≤
      pairCharge s oLeft oRight eLeft eRight p (false, false) +
        pairCharge s oLeft oRight eLeft eRight (false, false) q := by
  sorry

theorem conditionedPairSum {n : ℕ} {G : Type*} [DecidableEq G]
    (opt avoid require native : Costs n) (group : Fin n → G)
    (h : ∀ ij ∈ pairs n, opt ij +
      (if group ij.1 = group ij.2 then require ij else avoid ij) ≤ native ij) :
    (pairs n).sum opt + partitionCost avoid require group Finset.univ ≤
      (pairs n).sum native := by
  sorry

theorem cutLowerBoundsPartition {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (bound : ℤ)
    (hAvoid : ∀ ij ∈ pairs n, 0 ≤ avoid ij)
    (hRequire : ∀ ij ∈ pairs n, 0 ≤ require ij)
    (hGroup : Nontrivial group) (hCut : CutLower avoid bound) :
    bound ≤ partitionCost avoid require group Finset.univ := by
  sorry

theorem strictAnchorForcing {A : Type*} (cost : A → ℤ) (realizes : A → Prop)
    (opt incumbent : A) (pairBaseline outsideLoss : ℤ)
    (hOpt : cost opt ≤ cost incumbent)
    (hOutside : ∀ a, ¬ realizes a → pairBaseline + outsideLoss ≤ cost a)
    (hStrict : cost incumbent - pairBaseline < outsideLoss) : realizes opt := by
  sorry

theorem partitionBlockRecurrence {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (S T : Finset (Fin n))
    (hSubset : T ⊆ S)
    (hSame : ∀ i ∈ T, ∀ j ∈ T, group i = group j)
    (hDifferent : ∀ i ∈ T, ∀ j ∈ S \ T, group i ≠ group j) :
    partitionCost avoid require group S =
      internalCost require T + internalCost avoid S - internalCost avoid T -
        internalCost avoid (S \ T) + partitionCost avoid require group (S \ T) := by
  sorry

theorem differentPartnerMinimum {L : Type*} [DecidableEq L] (cost : L → ℤ)
    (best second forbidden : L) (hne : best ≠ second)
    (hBest : ∀ label, cost best ≤ cost label)
    (hSecond : ∀ label, label ≠ best → cost second ≤ cost label) :
    IsLeast (cost '' {label : L | label ≠ forbidden})
      (if best = forbidden then cost second else cost best) := by
  sorry

theorem allRowAnchorScoreSplit {n : ℕ} (opening extension : Costs n)
    (left right : List (Column n)) (anchor : Column n)
    (hFull : ∀ i, anchor.active i = true) :
    pathCost opening extension (fun _ => false) (left ++ (anchor :: right)) =
      pathCost opening extension (fun _ => false) left +
      (pairs n).sum anchor.substitution + pathCost opening extension (fun _ => false) right := by
  sorry

theorem independentBlockOptima {X : Type*} [Fintype X] {A : X → Type*}
    (cost : ∀ i, A i → ℤ) (chosen : ∀ i, A i)
    (hMin : ∀ i a, cost i (chosen i) ≤ cost i a) :
    ∀ alternatives : ∀ i, A i,
      (∑ i, cost i (chosen i)) ≤ ∑ i, cost i (alternatives i) := by
  sorry

theorem singletonStrictWitness :
    IsLeast {value : ℤ | ∃ group : Fin 4 → Bool, Nontrivial group ∧
      value = partitionCost singletonAvoid (fun _ => 0) group Finset.univ} 3 ∧
    IsLeast {value : ℤ | ∃ group : Fin 4 → Fin 4, Nontrivial group ∧
      value = partitionCost singletonAvoid singletonRequire group Finset.univ} 7 := by
  sorry

end

end AnchorCutsChallenge
