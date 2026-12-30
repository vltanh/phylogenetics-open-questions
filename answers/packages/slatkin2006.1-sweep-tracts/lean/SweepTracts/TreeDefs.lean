module

public import SweepTracts.NeutralDefs
public import SweepTracts.ThresholdDefs
public import SweepTracts.PedigreeDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- Rows in T use x and the remaining rows use u. -/
def splice (T : Finset I) (x u : I → A) (i : I) : A := if i ∈ T then x i else u i

def both (w : I → A → ℝ) (d : ℝ) (f g : (I → A) → ℝ) : ℝ :=
  jointMean w d (fun x y => f x * g y)

def dissent (C : (I → A) → Bool) (m : ℝ) (x : I → A) : ℝ :=
  (if C x then 0 else 1) - m

def vote (σ : A → Bool) (a : A) : ℝ := if σ a then 1 else 0

def tie (σ : A → Bool) (i : I) (x : I → A) : ℝ := vote σ (x i) - 2/3

def change (σ : A → Bool) (i j k ℓ : I) (x : I → A) : ℝ :=
  tripletChange (x i) (x j) (x k) (σ (x ℓ))

def collision (i j k : I) (x : I → A) : ℝ := together i j x * together j k x

def fairVote (w : I → A → ℝ) (σ : A → Bool) (k : I) : Prop :=
  ∑ a, w k a * vote σ a = 2/3

def rowSet {J : Type*} [Fintype J] (j : J → I) : Finset I :=
  Finset.univ.image j

def uniformRows {J : Type*} (w : I → A → ℝ) (j : J → I) : Prop :=
  Function.Injective j ∧ ∀ a b, w (j a) b = uniformCell A

def distinct {X : Type*} (a b c : X) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def triangle (i j k : I) : Finset (I × I) := {(i,j),(i,k),(j,k)}

def weights (i j : I) (e : I × I) : ℝ := if e = (i,j) then -2/3 else 1/3

/-- The first root generation can distinguish the outgroup population. -/
abbrev RootRows (A I : Type*) := (A ⊕ A → I) × I

def rootValid (w : I → A → ℝ) (σ : A → Bool) (last : I) :
    Finset I → List (RootRows A I) → Prop
  | S, [] => last ∉ S ∧ fairVote w σ last
  | S, (j,k) :: ρ =>
    uniformRows w j ∧ k ∉ rowSet j ∧ fairVote w σ k ∧
    Disjoint S (insert k (rowSet j)) ∧ rootValid w σ last (S ∪ insert k (rowSet j)) ρ

def branchFree (w : I → A → ℝ) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) :
    Finset I → List (A → I) → Prop
  | S, [] => rootValid w σ last S ρ
  | S, j :: s =>
    Function.Injective j ∧ Disjoint S (rowSet j) ∧ branchFree w σ last ρ (S ∪ rowSet j) s

def branchValid (w : I → A → ℝ) (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) :
    Finset I → List (A → I) → Prop
  | S, [] => rootValid w σ last S ρ
  | S, j :: s =>
    uniformRows w j ∧ Disjoint S (rowSet j) ∧ branchValid w σ last ρ (S ∪ rowSet j) s

/-- Terminal ancestry may have any dependence between loci. -/
def terminal (w : I → A → ℝ) (S : Finset I) (pick : (I → A) → A × A × A) : Prop :=
  (∀ x y, (∀ i ∈ S, x i = y i) → pick x = pick y) ∧
  (∀ x, productLaw w x ≠ 0 → (pick x).1 ≠ (pick x).2.1)

/-- Concordance after all populations join. A true vote marks discordance. -/
def rootMatch (σ : A → Bool) (last : I) :
    List (RootRows A I) → A ⊕ A → A ⊕ A → A ⊕ A → (I → A) → Bool
  | [], _, _, _, x => !(σ (x last))
  | (j,k) :: ρ, a, b, c, x =>
    let p := x (j a)
    let q := x (j b)
    let r := x (j c)
    if p = q then
      if q = r then !(σ (x k)) else true
    else if p = r ∨ q = r then false
    else rootMatch σ last ρ (.inl p) (.inl q) (.inl r) x

/-- Concordance on the sister population branch or in the common ancestor. -/
def branchMatch (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) :
    List (A → I) → A → A → A → (I → A) → Bool
  | [], a, b, c, x => if a = b then true else rootMatch σ last ρ (.inl a) (.inl b) (.inr c) x
  | j :: s, a, b, c, x =>
    if a = b then true else branchMatch σ last ρ s (x (j a)) (x (j b)) c x

def treeMatch (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (s : List (A → I)) (pick : (I → A) → A × A × A) (x : I → A) : Bool :=
  branchMatch σ last ρ s (pick x).1 (pick x).2.1 (pick x).2.2 x

def neutralAgreement (A : Type*) [Fintype A] (L : ℕ) : ℝ :=
  1 - (2/3)*(1-uniformCell A)^L

def rootSignal (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (a b c : A ⊕ A) :
    (I → A) → ℝ := dissent (rootMatch σ last ρ a b c) (2/3)

def branchSignal (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (s : List (A → I)) (a b c : A) : (I → A) → ℝ :=
  dissent (branchMatch σ last ρ s a b c) ((2/3)*(1-uniformCell A)^s.length)

def rootRestart (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (i j k : I)
    (x u : I → A) : ℝ := by
  classical
  exact if distinct (x i) (x j) (x k) then
    rootSignal σ last ρ (.inl (x i)) (.inl (x j)) (.inl (x k)) u else 0

def branchRestart (σ : A → Bool) (last : I) (ρ : List (RootRows A I))
    (s : List (A → I)) (i j : I) (c : A) (x u : I → A) : ℝ :=
  if x i = x j then 0 else branchSignal σ last ρ s (x i) (x j) c u

def rootEdges (ρ : List (RootRows A I)) (a b c : A ⊕ A) : Finset (I × I) :=
  match ρ with
  | [] => ∅
  | (j,_) :: _ => triangle (j a) (j b) (j c)

def branchEdges (s : List (A → I)) (a b : A) : Finset (I × I) :=
  match s with
  | [] => ∅
  | j :: _ => {(j a,j b)}

def budget (q t : ℝ) : ℝ := t^2 * q / (1-t^2)

def rootBound (q t : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  budget q t * (z+18) + t*q + t*(1-q)^n

def branchBound (q t : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  budget q t * (z+2) + rootBound q t n 3

end SweepTracts
