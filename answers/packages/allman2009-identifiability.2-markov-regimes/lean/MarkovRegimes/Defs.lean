module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace MarkovRegimes

open scoped BigOperators

abbrev Word (alphabet length : ℕ) := Fin length → Fin alphabet
abbrev Square (regimes : ℕ) := Matrix (Fin regimes) (Fin regimes) ℝ

structure Model (r d m : ℕ) where
  transition : Square r
  emission : Word d m → Fin d → Fin r → ℝ
  initial : Word d m → Fin r → ℝ

variable {r d m : ℕ}

def Model.Stochastic (P : Model r d m) : Prop :=
  (∀ i j, 0 ≤ P.transition i j) ∧ (∀ i, ∑ j, P.transition i j = 1) ∧
  (∀ h y i, 0 ≤ P.emission h y i) ∧ (∀ h i, ∑ y, P.emission h y i = 1) ∧
  (∀ h i, 0 ≤ P.initial h i) ∧ (∑ h, ∑ i, P.initial h i) = 1

def Model.Positive (P : Model r d m) : Prop :=
  (∀ i j, 0 < P.transition i j) ∧ (∀ h y i, 0 < P.emission h y i) ∧
  (∀ h i, 0 < P.initial h i)

def advance (h : Word d m) (y : Fin d) : Word d m :=
  fun i => if w : i.val + 1 < m then h ⟨i.val + 1, w⟩ else y

def follow (h : Word d m) (s : List (Fin d)) : Word d m := s.foldl advance h

noncomputable def edge (P : Model r d m) (h : Word d m) (y : Fin d) : Square r :=
  P.transition * Matrix.diagonal (P.emission h y)

noncomputable def path (P : Model r d m) (h : Word d m) : List (Fin d) → Square r
  | [] => 1
  | y :: tail => edge P h y * path P (advance h y) tail

noncomputable def massAt (P : Model r d m) (x : List (Fin d)) (i : Fin r) : ℝ :=
  ∑ h : Word d m, if List.ofFn h = x.take m then
    ∑ j, P.initial h j * path P h (x.drop m) j i else 0

noncomputable def probability (P : Model r d m) (x : List (Fin d)) : ℝ :=
  ∑ i, massAt P x i

noncomputable def leftFactor (P : Model r d m) (h : Word d m) (k : ℕ) :
    Matrix (Word d k) (Fin r) ℝ :=
  fun u i => massAt P (List.ofFn u ++ List.ofFn h) i

noncomputable def rightFactor (P : Model r d m) (h : Word d m) (k : ℕ) :
    Matrix (Fin r) (Word d k) ℝ :=
  fun i v => ∑ j, path P h (List.ofFn v) i j

noncomputable def firstBlock (P : Model r d m) (h : Word d m) (k : ℕ) :
    Matrix (Word d k) (Word d k) ℝ :=
  fun u v => probability P (List.ofFn u ++ List.ofFn h ++ List.ofFn v)

noncomputable def extendedBlock (P : Model r d m) (h : Word d m) (y : Fin d) (k : ℕ) :
    Matrix (Word d k) (Word d k) ℝ :=
  fun u v => probability P (List.ofFn u ++ List.ofFn h ++ [y] ++ List.ofFn v)

structure Rectangle (v : Word d m) where
  source : Word d m
  otherSource : Word d m
  output : Fin d
  otherOutput : Fin d
  differentSources : source ≠ otherSource
  differentOutputs : output ≠ otherOutput
  firstEdge : advance source output = v
  secondEdge : advance otherSource output = v
  otherEdges : advance source otherOutput = advance otherSource otherOutput

noncomputable def ratio {v : Word d m} (P : Model r d m) (R : Rectangle v) (i : Fin r) : ℝ :=
  (P.emission R.source R.otherOutput i * P.emission R.otherSource R.output i) /
    (P.emission R.source R.output i * P.emission R.otherSource R.otherOutput i)

noncomputable def rectangleProduct {v : Word d m} (P : Model r d m) (R : Rectangle v) :
    Square r :=
  (edge P R.source R.output)⁻¹ * edge P R.source R.otherOutput *
    (edge P R.otherSource R.otherOutput)⁻¹ * edge P R.otherSource R.output


noncomputable def basedEdge (P : Model r d m) (k : ℕ)
    (I J : Word d m → Fin r → Word d k) (h : Word d m) (y : Fin d) : Square r :=
  ((firstBlock P h k).submatrix (I h) (J h))⁻¹ *
    (extendedBlock P h y k).submatrix (I h) (J (advance h y))

noncomputable def basedRatio {v : Word d m} (P : Model r d m) (k : ℕ)
    (I J : Word d m → Fin r → Word d k) (R : Rectangle v) : Square r :=
  (basedEdge P k I J R.source R.output)⁻¹ *
    basedEdge P k I J R.source R.otherOutput *
    (basedEdge P k I J R.otherSource R.otherOutput)⁻¹ *
    basedEdge P k I J R.otherSource R.output

noncomputable def observableSlice {v : Word d m} (P : Model r d m) (k : ℕ)
    (I J : Word d m → Fin r → Word d k) (R : Rectangle v) :
    Matrix (Word d k) (Word d k) ℝ :=
  (firstBlock P v k).submatrix id (J v) * basedRatio P k I J R *
    ((firstBlock P v k).submatrix (I v) (J v))⁻¹ *
    (firstBlock P v k).submatrix (I v) id

def FullBlocks (P : Model r d m) (k : ℕ) : Prop :=
  ∀ h, (firstBlock P h k).rank = r

def Good (P : Model r d m) (k : ℕ) : Prop :=
  P.transition.det ≠ 0 ∧ FullBlocks P k ∧
  ∀ v, ∃ R : Rectangle v, Function.Injective (ratio P R)

def SameData {s : ℕ} (P : Model r d m) (Q : Model s d m) (length : ℕ) : Prop :=
  ∀ w : Word d length, probability P (List.ofFn w) = probability Q (List.ofFn w)

def Relabeled (P Q : Model r d m) : Prop :=
  ∃ σ : Equiv.Perm (Fin r),
    (∀ i j, Q.transition i j = P.transition (σ i) (σ j)) ∧
    (∀ h y i, Q.emission h y i = P.emission h y (σ i)) ∧
    (∀ h i, Q.initial h i = P.initial h (σ i))

noncomputable def startFromFirst (P : Model r d m) : Model r d m :=
  { P with initial := fun h j => ∑ i, P.initial h i * (P.transition ^ (m - 1)) i j }

def Stationary (P : Model r d m) : Prop :=
  ∀ h j, P.initial h j =
    ∑ source : Word d m, ∑ y : Fin d, if advance source y = h then
      ∑ i, P.initial source i * edge P source y i j else 0

abbrev Dynamics (r d m : ℕ) := (Fin r × Fin r) ⊕ (Word d m × Fin d × Fin r)
abbrev Parameters (r d m : ℕ) := Dynamics r d m ⊕ (Word d m × Fin r)

def dynamics (P : Model r d m) : Dynamics r d m → ℝ
  | .inl (i, j) => P.transition i j
  | .inr (h, y, i) => P.emission h y i

def parameters (P : Model r d m) : Parameters r d m → ℝ
  | .inl v => dynamics P v
  | .inr (h, i) => P.initial h i

def Generic {n : Type} (coordinates : Model r d m → n → ℝ)
    (domain claimed : Model r d m → Prop) : Prop :=
  ∃ polynomial : MvPolynomial n ℝ,
    (∃ P, domain P ∧ MvPolynomial.eval (coordinates P) polynomial ≠ 0) ∧
    ∀ P, domain P → MvPolynomial.eval (coordinates P) polynomial ≠ 0 → claimed P

def IgnoresOldest (P : Model r d m) : Prop :=
  ∀ h h', (∀ y, advance h y = advance h' y) →
    ∀ y i, P.emission h y i = P.emission h' y i

def AllLengths (P Q : Model r d m) : Prop :=
  ∀ k : ℕ, SameData P Q (m + k)

end MarkovRegimes
-- END SHARED DEFINITIONS
