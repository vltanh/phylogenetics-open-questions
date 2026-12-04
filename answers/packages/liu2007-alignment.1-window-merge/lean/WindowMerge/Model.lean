import Mathlib

open scoped BigOperators

namespace WindowMerge

abbrev Col (α : Type) (n : ℕ) := Fin n → Option α
abbrev Aln (α : Type) (n : ℕ) := List (Col α n)
abbrev Words (α : Type) (n : ℕ) := Fin n → List α

def occupied {α : Type} {n : ℕ} (c : Col α n) : Bool :=
  (List.finRange n).any fun i => (c i).isSome

def normalize {α : Type} {n : ℕ} (A : Aln α n) : Aln α n :=
  A.filter occupied

def rows {α : Type} {n : ℕ} (A : Aln α n) : Words α n :=
  fun i => A.filterMap fun c => c i

def legal {α : Type} {n : ℕ} (A : Aln α n) (W : Words α n) : Prop :=
  A = normalize A ∧ rows A = W

def p {α : Type} [DecidableEq α] (x y : Option α) : ℤ :=
  match x, y with
  | none, none => 0
  | some u, some v => if u = v then 2 else -1
  | _, _ => -2

def singleScore {α : Type} [DecidableEq α] {n : ℕ} (c : Col α n) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then p (c i) (c j) else 0

abbrev Joint (α : Type) (r t : ℕ) := List (Col α r × Col α t)

def left {α : Type} {r t : ℕ} (A : Joint α r t) : Aln α r :=
  normalize (A.map Prod.fst)

def right {α : Type} {r t : ℕ} (A : Joint α r t) : Aln α t :=
  normalize (A.map Prod.snd)

def jointColumnScore {α : Type} [DecidableEq α] {r t : ℕ}
    (c : Col α r × Col α t) : ℤ :=
  singleScore c.1 + singleScore c.2 + ∑ i : Fin r, ∑ j : Fin t, p (c.1 i) (c.2 j)

def jointScore {α : Type} [DecidableEq α] {r t : ℕ} (A : Joint α r t) : ℤ :=
  (A.map jointColumnScore).sum

inductive Block (α : Type) (n : ℕ)
  | locked : Col α n → Block α n
  | window : Words α n → Block α n

def synchronized {α : Type} {n : ℕ} (A : Aln α n) (W : Words α n) : Prop :=
  ∀ i j, W i = W j → ∀ c ∈ A, c i = c j

def EmitsBlock {α : Type} {n : ℕ} (compress : Bool) :
    Block α n → Aln α n → Prop
  | .locked c, A => occupied c = true ∧ A = [c]
  | .window W, A => legal A W ∧ (compress = true → synchronized A W)

inductive Emits {α : Type} {n : ℕ} (compress : Bool) :
    List (Block α n) → Aln α n → Prop
  | nil : Emits compress [] []
  | cons (b : Block α n) (bs : List (Block α n)) (A B : Aln α n) :
      EmitsBlock compress b A → Emits compress bs B → Emits compress (b :: bs) (A ++ B)

def mergeAllowed {α : Type} {r t : ℕ} (compress : Bool)
    (X : List (Block α r)) (Y : List (Block α t)) (A : Joint α r t) : Prop :=
  (∀ c ∈ A, occupied c.1 = true ∨ occupied c.2 = true) ∧
    Emits compress X (left A) ∧ Emits compress Y (right A)

def blockWords {α : Type} {n : ℕ} (B : Block α n) : Words α n :=
  match B with
  | .locked c => rows [c]
  | .window W => W

def blockConcat {α : Type} {n : ℕ} (bs : List (Block α n)) : Words α n :=
  fun i => bs.flatMap fun b => blockWords b i

inductive Widen {α : Type} {n : ℕ} : List (Block α n) → List (Block α n) → Prop
  | refl (bs : List (Block α n)) : Widen bs bs
  | window (pre mid post : List (Block α n)) :
      Widen (pre ++ mid ++ post) (pre ++ [.window (blockConcat mid)] ++ post)
  | trans {a b c : List (Block α n)} : Widen a b → Widen b c → Widen a c

inductive Walk {σ τ : Type} (E : σ → τ → σ → Prop) : σ → List τ → σ → Prop
  | nil (x : σ) : Walk E x [] x
  | cons {x y z : σ} {c : τ} {cs : List τ} :
      E x c y → Walk E y cs z → Walk E x (c :: cs) z

def ProductEdge {σ τ α : Type} {r t : ℕ}
    (X : σ → Col α r → σ → Prop) (Y : τ → Col α t → τ → Prop)
    (i : σ × τ) (c : Col α r × Col α t) (j : σ × τ) : Prop :=
  (X i.1 c.1 j.1 ∧ Y i.2 c.2 j.2) ∨
    (X i.1 c.1 j.1 ∧ i.2 = j.2 ∧ c.2 = (fun _ => none)) ∨
    (i.1 = j.1 ∧ c.1 = (fun _ => none) ∧ Y i.2 c.2 j.2)

inductive Letter
  | a
  | b
  deriving DecidableEq

def witnessX (r : ℕ) : Words Letter (2 * r) :=
  fun i => [if i.val < r then .a else .b]

def witnessY (t : ℕ) : Words Letter t :=
  fun _ => [.a, .b]

def xColumn (r : ℕ) : Col Letter (2 * r) :=
  fun i => some (if i.val < r then .a else .b)

def yColumns (t : ℕ) : Aln Letter t :=
  [fun _ => some .a, fun _ => some .b]

def frozenX (r : ℕ) : List (Block Letter (2 * r)) :=
  [.locked (xColumn r)]

def frozenY (t : ℕ) : List (Block Letter t) :=
  (yColumns t).map Block.locked

def base (r t : ℕ) : ℤ :=
  4 * (Nat.choose r 2 : ℤ) + 4 * (Nat.choose t 2 : ℤ) - 4 * (r : ℤ)^2

def unrestricted {α : Type} {r t : ℕ} (X : Words α r) (Y : Words α t)
    (A : Joint α r t) : Prop :=
  rows (left A) = X ∧ rows (right A) = Y

def optimalValue {α : Type} [DecidableEq α] {r t : ℕ}
    (feasible : Joint α r t → Prop) (v : ℤ) : Prop :=
  (∃ A, feasible A ∧ jointScore A = v) ∧ ∀ A, feasible A → jointScore A ≤ v

end WindowMerge
