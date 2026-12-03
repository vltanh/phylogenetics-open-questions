import Mathlib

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

namespace MarkovRegimesChallenge

open MarkovRegimes
open scoped BigOperators

theorem block_factorization {r d m : ℕ} (P : Model r d m) (valid : P.Stochastic)
    (k : ℕ) (h : Word d m) (y : Fin d) :
    firstBlock P h k = leftFactor P h k * rightFactor P h k ∧
    extendedBlock P h y k =
      leftFactor P h k * edge P h y * rightFactor P (advance h y) k ∧
    (∀ i, ∑ v, rightFactor P h k i v = 1) := by
  sorry

theorem block_gauges {r d m : ℕ} (P Q : Model r d m)
    (validP : P.Stochastic) (validQ : Q.Stochastic)
    (k : ℕ) (ranks : FullBlocks P k) (data : SameData P Q (m + 2 * k + 1)) :
    ∃ S : Word d m → Square r,
      (∀ h, (S h).det ≠ 0 ∧ (∀ i, ∑ j, S h i j = 1) ∧
        leftFactor Q h k = leftFactor P h k * S h ∧
        rightFactor Q h k = (S h)⁻¹ * rightFactor P h k) ∧
      ∀ h y, edge Q h y = (S h)⁻¹ * edge P h y * S (advance h y) := by
  sorry

theorem observable_kruskal_slices {r d m : ℕ} (P : Model r d m)
    (valid : P.Stochastic) (positive : P.Positive) (invertible : P.transition.det ≠ 0)
    (k : ℕ) (v : Word d m) (R : Rectangle v) (I J : Word d m → Fin r → Word d k)
    (minors : ∀ h, ((firstBlock P h k).submatrix (I h) (J h)).det ≠ 0)
    (separating : Function.Injective (ratio P R)) :
    rectangleProduct P R = Matrix.diagonal (ratio P R) ∧
    observableSlice P k I J R =
      leftFactor P v k * Matrix.diagonal (ratio P R) * rightFactor P v k ∧
    ∀ i j : Fin r, i ≠ j →
      (ratio P R j) - (ratio P R i) ≠ 0 := by
  sorry

theorem normalized_slice_uniqueness {r d k : ℕ}
    (L L' : Matrix (Word d k) (Fin r) ℝ) (C C' : Matrix (Fin r) (Word d k) ℝ)
    (delta delta' : Fin r → ℝ) (full : (L * C).rank = r)
    (separating : Function.Injective delta)
    (normalized : ∀ i, (∑ v, C i v) = 1 ∧ (∑ v, C' i v) = 1)
    (slice0 : L * C = L' * C')
    (slice1 : L * Matrix.diagonal delta * C = L' * Matrix.diagonal delta' * C') :
    ∃ σ : Equiv.Perm (Fin r),
      (∀ u i, L' u i = L u (σ i)) ∧ (∀ i v, C' i v = C (σ i) v) ∧
      ∀ i, delta' i = delta (σ i) := by
  sorry

theorem exact_identifiability {r d m : ℕ} (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m)
    (P Q : Model r d m) (validP : P.Stochastic) (positive : P.Positive)
    (validQ : Q.Stochastic) (k : ℕ) (good : Good P k)
    (data : SameData P Q (m + 2 * k + 1)) :
    Relabeled P Q := by
  sorry

theorem source_initial_identifiability {r d m : ℕ}
    (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m) (P Q : Model r d m)
    (validP : P.Stochastic) (positive : P.Positive) (validQ : Q.Stochastic)
    (k : ℕ) (good : Good (startFromFirst P) k)
    (data : SameData (startFromFirst P) (startFromFirst Q) (m + 2 * k + 1)) :
    Relabeled P Q := by
  sorry

theorem generic_conditions {r d m : ℕ} (hr : 0 < r) (hd : 2 ≤ d) (hm : 0 < m)
    (k : ℕ) (capacity : r ≤ (k + d - 1).choose (d - 1)) :
    (Generic (parameters (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive) (fun P => Good P k)) ∧
    (Generic (parameters (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive) (fun P => Good (startFromFirst P) k)) ∧
    (Generic (dynamics (r := r) (d := d) (m := m))
      (fun P => P.Stochastic ∧ P.Positive ∧ Stationary P) (fun P => Good P k)) := by
  sorry

theorem minimality {r s d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (P : Model r d m) (Q : Model s d m)
    (validP : P.Stochastic) (positive : P.Positive) (validQ : Q.Stochastic)
    (k : ℕ) (good : Good P k) (data : SameData P Q (m + 2 * k + 1)) :
    r ≤ s ∧ (2 ≤ r → s ≤ r → ¬ IgnoresOldest Q) := by
  sorry

theorem nongeneric_obstructions (m : ℕ) (hm : 0 < m) :
    (∃ P Q : Model 2 2 m, P.Stochastic ∧ Q.Stochastic ∧ P.Positive ∧ Q.Positive ∧
      P.transition.det ≠ 0 ∧ Q.transition.det ≠ 0 ∧
      AllLengths P Q ∧ ¬ Relabeled P Q) ∧
    (∃ P Q : Model 2 2 m, P.Stochastic ∧ Q.Stochastic ∧ P.Positive ∧ Q.Positive ∧
      P.transition.det = 0 ∧ Q.transition.det = 0 ∧
      (∀ h, P.emission h 1 0 ≠ P.emission h 1 1 ∧ Q.emission h 1 0 ≠ Q.emission h 1 1) ∧
      AllLengths P Q ∧ ¬ Relabeled P Q) := by
  sorry

end MarkovRegimesChallenge
