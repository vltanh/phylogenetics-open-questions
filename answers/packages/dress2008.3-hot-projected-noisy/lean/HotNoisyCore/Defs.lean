import Mathlib

namespace HotNoisyCore

noncomputable section

abbrev Residue := ℕ × ℕ
abbrev Alignment := Residue → ℕ

def indices (h t : Alignment) (p : Residue) : ℕ × ℕ := (h p, t p)

def rowOrdered (a : Alignment) : Prop :=
  ∀ r i j : ℕ, i < j → a (r, i) < a (r, j)

def columnKey (h t : Alignment) (p : Residue) : ℕ := h p + t p

def internalBreaks {α : Type} [DecidableEq α] : List α → ℕ
  | [] => 0
  | a :: rest =>
    (match rest with
    | [] => 0
    | b :: _ => if a = b then 0 else 1) + internalBreaks rest

def cyclicBreaks {α : Type} [DecidableEq α] (w : List α) : ℕ :=
  internalBreaks w + if w.head? = w.getLast? then 0 else 1

def histogram {α : Type} [DecidableEq α] (w : List α) : α → ℕ :=
  fun a => w.count a

def wordCount {α : Type} [Fintype α] (m : ℕ) (P : List α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin m → α => P (List.ofFn w)).card

def shuffledCount {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (counts : α → ℕ) (breaks : ℕ) : ℕ :=
  wordCount m fun w => histogram w = counts ∧ cyclicBreaks w = breaks

def linearCount {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (counts : α → ℕ) (first last : α) (breaks : ℕ) : ℕ :=
  wordCount m fun w => histogram w = counts ∧
    w.head? = some first ∧ w.getLast? = some last ∧ internalBreaks w = breaks

def binaryMultiplicity (a b : ℕ) : Bool → ℕ :=
  fun bit => if bit then b else a

def decCount {α : Type} [DecidableEq α] (counts : α → ℕ) (a : α) : α → ℕ :=
  fun b => if b = a then counts b - 1 else counts b

def exactQ {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (counts : α → ℕ) (breaks : ℕ) : ℚ :=
  (wordCount m (fun w => histogram w = counts ∧ breaks < cyclicBreaks w) : ℚ) /
    (wordCount m (fun w => histogram w = counts) : ℚ)

def noisy {α : Type} [Fintype α] [DecidableEq α] (w : List α) : ℚ :=
  exactQ w.length (histogram w) (cyclicBreaks w)

def subwords {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest =>
      let smaller := subwords rest
      smaller ++ smaller.map (a :: ·)

def minimumInternal {α : Type} [DecidableEq α]
    (word : List α) (counts : α → ℕ) (first last : α) : Option ℕ := by
  classical
  exact (((subwords word).filter fun w => decide (histogram w = counts ∧
    w.head? = some first ∧ w.getLast? = some last)).map internalBreaks).min?

def nextMinimum {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (counts : α → ℕ) (first last a : α) : Option ℕ := by
  classical
  let skip := (minimumInternal word counts first last).toList
  let singleton := if first = a ∧ last = a ∧ counts = histogram [a] then [0] else []
  let take := if last = a ∧ 0 < counts a then
    (Finset.univ.toList : List α).flatMap fun p =>
      ((minimumInternal word (decCount counts a) first p).map
        (fun e => e + if p = a then 0 else 1)).toList
    else []
  exact (skip ++ singleton ++ take).min?

def minCircular {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (counts : α → ℕ) : Option ℕ :=
  ((Finset.univ.toList : List (α × α)).flatMap fun p =>
    ((minimumInternal word counts p.1 p.2).map
      (fun x => x + if p.1 = p.2 then 0 else 1)).toList).min?

def acceptable {α : Type} [Fintype α] [DecidableEq α] (tau : ℚ) (w : List α) : Prop :=
  w = [] ∨ tau ≤ noisy w

def literalBest {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (tau : ℚ) : ℕ := by
  classical
  exact (((subwords word).filter fun w => decide (acceptable tau w)).map List.length).max?.getD 0

def bestByCounts {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (tau : ℚ) : ℕ := by
  classical
  let vectors := (Finset.univ.toList : List (α → Fin (word.length + 1)))
  let accepted := vectors.filterMap fun vector =>
    let counts : α → ℕ := fun a => vector a
    let m := ∑ a, counts a
    (minCircular word counts).bind fun e =>
      if tau ≤ exactQ m counts e then some m else none
  exact accepted.max?.getD 0

end

end HotNoisyCore
