import Mathlib

noncomputable section

/-! Finite marker and convolution model. No stochastic-process equivalence is
assumed as an axiom. The manuscript derives that interpretation separately. -/
namespace NNISearch

def Compatible (a b : Finset ℕ) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def CompatibleFamily (f : Finset (Finset ℕ)) : Prop :=
  ∀ a ∈ f, ∀ b ∈ f, Compatible a b

def marker (b : Bool) : Finset ℕ := if b then {2, 3} else {0, 1}

def witness (i : Fin 8) : Finset ℕ :=
  ![{0, 2}, {0, 3}, {1, 2}, {1, 3},
    {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}] i

def destroyed (i : Fin 8) : Finset Bool :=
  if i.val < 4 then {false, true}
  else if i.val < 6 then {true} else {false}

def OneReplace {α : Type*} [DecidableEq α] (a b : Finset α) : Prop :=
  ∃ old new, b = insert new (a.erase old)

inductive EditPath {α : Type*} [DecidableEq α] : ℕ → Finset α → Finset α → Prop
  | nil (a) : EditPath 0 a a
  | snoc {k a b c} : EditPath k a b → OneReplace b c → EditPath (k + 1) a c

def missing {α : Type*} [DecidableEq α] (markers state : Finset α) : ℕ :=
  (markers \ state).card

structure Block where
  zero : ℝ
  one : ℝ
  two : ℝ

def Block.Valid (b : Block) : Prop :=
  0 ≤ b.zero ∧ 0 ≤ b.one ∧ 0 ≤ b.two ∧ b.zero + b.one + b.two = 1

def block (x y : ℝ) : Block :=
  let q₁ := 2 * x ^ 2 * (1 - y) ^ 2 / 9
  let q₂ := 2 * x ^ 2 * (1 - y ^ 2) / 3
  ⟨1 - q₁ - q₂, q₁, q₂⟩

def factor (b : Block) (z : ℝ) : ℝ := b.zero + b.one * z + b.two * z ^ 2

abbrev Law := List (ℕ × ℝ)

def Nonnegative (p : Law) : Prop := ∀ a ∈ p, 0 ≤ a.2

def pgf (p : Law) (z : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => w * z ^ j + pgf ps z

def cdf (p : Law) (k : ℕ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => (if j ≤ k then w else 0) + cdf ps k

def push (j : ℕ) (w : ℝ) (p : Law) : Law :=
  p.map fun a => (a.1 + j, w * a.2)

def distribution : List Block → Law
  | [] => [(0, 1)]
  | b :: bs =>
      push 0 b.zero (distribution bs) ++
      push 1 b.one (distribution bs) ++
      push 2 b.two (distribution bs)

def productFactor (bs : List Block) (z : ℝ) : ℝ :=
  (bs.map fun b => factor b z).prod

/-- Polynomial-time coefficient recurrence. In the `k=0` case negative-index
coefficients are omitted rather than interpreted using natural subtraction. -/
def coefficient : List Block → ℕ → ℝ
  | [], k => if k = 0 then 1 else 0
  | b :: bs, 0 => b.zero * coefficient bs 0
  | b :: bs, 1 => b.zero * coefficient bs 1 + b.one * coefficient bs 0
  | b :: bs, k + 2 => b.zero * coefficient bs (k + 2) +
      b.one * coefficient bs (k + 1) + b.two * coefficient bs k

def massAt (p : Law) (k : ℕ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => (if j = k then w else 0) + massAt ps k

def explicitBlock : Block := block (999 / 1000) (1 / 1000)
def beta : ℝ := 16 * (factor explicitBlock (1 / 2)) ^ 3

end NNISearch
