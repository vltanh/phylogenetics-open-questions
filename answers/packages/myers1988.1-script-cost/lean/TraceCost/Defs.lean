module
public import Mathlib
@[expose] public noncomputable section
namespace TraceCost
open Finset
open scoped Classical

variable {α : Type}

inductive Script (w : α → α → ℕ) (fee : ℕ → ℕ) : List α → List α → ℕ → ℕ → Prop
  | done : Script w fee [] [] 0 0
  | pair {A B c n} (a b : α) : Script w fee A B c n →
      Script w fee (a::A) (b::B) (w a b + c) (n+1)
  | del {A B c n} (X : List α) : X ≠ [] → Script w fee A B c n →
      Script w fee (X++A) B (fee X.length + c) (n+1)
  | ins {A B c n} (Y : List α) : Y ≠ [] → Script w fee A B c n →
      Script w fee A (Y++B) (fee Y.length + c) (n+1)

def Best (w : α → α → ℕ) (fee : ℕ → ℕ) (A B : List α) (s : ℕ) : Prop :=
  (∃ n, Script w fee A B s n) ∧ ∀ c n, Script w fee A B c n → s ≤ c

def flat (_ _ : α) := 0
def linearFee (k : ℕ) := k+1
def diff (m n : ℕ) := (m-n)+(n-m)
def price (m n : ℕ) := if m=n then 0 else linearFee (diff m n)

def unequal (a b : α) := if a = b then 0 else 2
def opening (_ : ℕ) := 1

def missingBlock (A B : List α) : Prop :=
  ∃ P X S : List α, X ≠ [] ∧ A = P ++ X ++ S ∧ B = P ++ S

def gapScore (A B : List α) : ℕ :=
  if A = B then 0 else if missingBlock A B ∨ missingBlock B A then 1 else 2

def common (A B : List α) (l : ℕ) :=
  l ≤ A.length ∧ l ≤ B.length ∧ A.take l = B.take l

def tailCommon (A B : List α) (l : ℕ) :=
  l ≤ A.length ∧ l ≤ B.length ∧ A.drop (A.length-l) = B.drop (B.length-l)

def longest (F : ℕ → Prop) (l : ℕ) : Prop := F l ∧ ∀ i, F i → i ≤ l

inductive Rectangle : ℕ → ℕ → ℕ → Prop
  | stop (m n) : m ≤ 1 ∨ n = 0 → Rectangle m n 0
  | branch {m n x y l r} : 2 ≤ m → 0 < n → x+y=n →
      Rectangle (m/2) x l → Rectangle (m-m/2) y r →
      Rectangle m n (m*n+l+r)

inductive Pending : Bool → ℕ → ℕ → Prop
  | empty : Pending false 0 0
  | task {b w s} (j : ℕ) : 0 < j → Pending b w s → Pending false (w+j) (s+1)
  | terminal {w s} : Pending false w s → Pending true w (s+1)

end TraceCost
