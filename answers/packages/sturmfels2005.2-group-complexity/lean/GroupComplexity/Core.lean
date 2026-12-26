import Mathlib

noncomputable section

open scoped Classical NNReal

namespace GroupComplexity

abbrev Row (n : ℕ) (G : Type*) := Fin (n + 1) → G
abbrev Table (n : ℕ) (G : Type*) := Multiset (Row n G)

def column {n : ℕ} {G : Type*} (T : Table n G) (i : Fin (n + 1)) : Multiset G :=
  T.map (fun r => r i)

def SameMargins {n : ℕ} {G : Type*} (A B : Table n G) : Prop :=
  ∀ i, column A i = column B i

def Legal {n : ℕ} {G : Type*} (P : Row n G → Prop) (T : Table n G) : Prop :=
  ∀ r ∈ T, P r

def Flow {n : ℕ} {G : Type*} [Group G] (r : Row n G) : Prop :=
  (List.ofFn r).prod = 1

def Move {n : ℕ} {G : Type*} (P : Row n G → Prop) (d : ℕ)
    (A B : Table n G) : Prop :=
  Legal P A ∧ Legal P B ∧ ∃ K S T : Table n G,
    A = K + S ∧ B = K + T ∧ S.card ≤ d ∧ T.card ≤ d ∧ SameMargins S T

def DegreeBound {n : ℕ} {G : Type*} (P : Row n G → Prop) (d : ℕ) : Prop :=
  ∀ A B : Table n G, Legal P A → Legal P B → SameMargins A B →
    Relation.ReflTransGen (Move P d) A B

def TwoOutput {G : Type*} [Group G] (a b : G) (r : Row 2 G) : Prop :=
  r 0 * r 1 = r 2 ∧ (r 2 = a ∨ r 2 = b)

def push {n : ℕ} {G Q : Type*} (f : G → Q) (T : Table n G) : Table n Q :=
  T.map (fun r => f ∘ r)

def CentralKernel {G Q : Type*} [Group G] [Group Q] (f : G →* Q) : Prop :=
  ∀ k : G, f k = 1 → ∀ g : G, k * g = g * k

def KernelCondition {G Q : Type*} [Group G] [Group Q] (f : G →* Q) : Prop :=
  ∀ w : List (G × G),
    let z := (w.map (fun (a, b) => a * b * a⁻¹ * b⁻¹)).prod
    f z = 1 → z = 1

def Lifts {n : ℕ} {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (A B : Table n Q) : Prop :=
  ∃ A' B' : Table n G, Legal Flow A' ∧ Legal Flow B' ∧
    SameMargins A' B' ∧ push f A' = A ∧ push f B' = B

def EveryFiberLifts {G Q : Type*} [Group G] [Group Q] (f : G →* Q) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ A B : Table n Q,
    Legal Flow A → Legal Flow B → SameMargins A B → Lifts f A B

def MatchEdge {n s : ℕ} (m : Fin (n + 1) → Equiv.Perm (Fin s))
    (v w : Sum (Fin s) (Fin s)) : Prop :=
  ∃ i a, v = Sum.inl a ∧ w = Sum.inr (m i a)

def MatchedBalance {n s : ℕ} {G : Type*} [Group G]
    (m : Fin (n + 1) → Equiv.Perm (Fin s)) (w : Fin s → Row n G) : Prop :=
  ∀ v : Sum (Fin s) (Fin s),
    (List.ofFn (fun a : Fin s =>
      if Relation.EqvGen (MatchEdge m) v (Sum.inl a) then (List.ofFn (w a)).prod else 1)).prod =
    (List.ofFn (fun b : Fin s =>
      if Relation.EqvGen (MatchEdge m) v (Sum.inr b) then
        (List.ofFn (fun i => w ((m i).symm b) i)).prod else 1)).prod

def copyRows {n : ℕ} {G : Type*} (M : ℕ) (T : Table n G) : Table n G := M • T

def monomial {n : ℕ} {G : Type*} (x : Row n G → ℝ≥0) (T : Table n G) : ℝ≥0 :=
  (T.map x).prod

def HasEquations {n : ℕ} {G : Type*} [Group G] (x : Row n G → ℝ≥0)
    (bound : Table n G → Prop) : Prop :=
  ∀ A B : Table n G, Legal Flow A → Legal Flow B → SameMargins A B →
    bound A → monomial x A = monomial x B

abbrev Perm3 := Equiv.Perm (Fin 3)

def s3Label (i : Fin 6) : Perm3 :=
  (![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
     Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2] : Fin 6 → Perm3) i

def s3Row (a b c : Fin 6) : Row 2 Perm3 := ![s3Label a, s3Label b, s3Label c]

def s3A : Table 2 Perm3 :=
  ↑([s3Row 0 0 0, s3Row 0 0 0, s3Row 1 2 4, s3Row 1 3 5,
    s3Row 2 5 4, s3Row 3 4 0, s3Row 4 1 5, s3Row 5 1 4] : List (Row 2 Perm3))

def s3B : Table 2 Perm3 :=
  ↑([s3Row 0 4 4, s3Row 0 5 5, s3Row 1 1 0, s3Row 1 1 0,
    s3Row 2 2 0, s3Row 3 3 4, s3Row 4 0 4, s3Row 5 0 5] : List (Row 2 Perm3))

def S3Fiber (T : Table 2 Perm3) : Prop :=
  Legal (fun r => r 0 * r 1 = r 2) T ∧
  column T 0 = ↑([0, 0, 1, 1, 2, 3, 4, 5].map s3Label) ∧
  column T 1 = ↑([0, 0, 1, 1, 2, 3, 4, 5].map s3Label) ∧
  column T 2 = ↑([0, 0, 0, 4, 4, 4, 5, 5].map s3Label)

end GroupComplexity
