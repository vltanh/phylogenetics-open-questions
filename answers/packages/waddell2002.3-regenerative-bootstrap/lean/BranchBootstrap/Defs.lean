import Mathlib

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace BranchBootstrapChallenge

structure RootedTree (v e l : ℕ) where
  root : Fin v
  parent : Fin e → Fin v
  child : Fin e → Fin v
  depth : Fin v → ℕ
  leaf : Fin l → Fin v
  strictDepth : ∀ i, depth (parent i) < depth (child i)
  rootNoParent : ∀ i, child i ≠ root
  oneParent : ∀ j, j ≠ root → ∃! i, child i = j
  distinctLeaves : Function.Injective leaf
  terminalLeaves : ∀ j, (∃ i, leaf i = j) ↔ (∀ i, parent i ≠ j)

abbrev Pattern (q l : ℕ) := Fin l → Fin q
abbrev Exponent (e : ℕ) := Fin e → ℕ
abbrev Coefficients (e : ℕ) := Exponent e → ℝ

def distribution {q : ℕ} (pi : Fin q → ℝ) : Prop :=
  (∀ i, 0 < pi i) ∧ (∑ i : Fin q, pi i) = 1

def treeSiteLikelihood {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (f : Fin e → ℝ) (x : Pattern q l) : ℝ :=
  ∑ s : Fin v → Fin q, if ∀ i, s (T.leaf i) = x i then
    pi (s T.root) * ∏ j : Fin e,
      (f j * (if s (T.parent j) = s (T.child j) then 1 else 0) +
        (1 - f j) * pi (s (T.child j)))
  else 0

def copyLikelihood {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (x : Pattern q l) (c : Exponent e) : ℝ :=
  if ∀ i, c i ≤ 1 then treeSiteLikelihood T pi (fun j => (c j : ℝ)) x else 0

def degreeBox (e m : ℕ) : Finset (Exponent e) :=
  Finset.univ.image (fun c : Fin e → Fin (m+1) => fun i => (c i).val)

def likelihoodTerm {e : ℕ} (m : ℕ) (f : Fin e → ℝ) (c : Exponent e) : ℝ :=
  ∏ j : Fin e, f j ^ (c j) * (1 - f j) ^ (m - c j)

def evalBasis {e : ℕ} (m : ℕ) (B : Coefficients e) (f : Fin e → ℝ) : ℝ :=
  (degreeBox e m).sum fun c => B c * likelihoodTerm m f c

def exponentSub {e : ℕ} (c z : Exponent e) : Exponent e := fun i => c i - z i

def addSite {e : ℕ} (a b : Coefficients e) : Coefficients e := fun c =>
  (degreeBox e 1).sum fun z =>
    if ∀ i, z i ≤ c i then a z * b (exponentSub c z) else 0

def alignmentCoefficients {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ) :
    List (Pattern q l) → Coefficients e
  | [] => fun c => if c = (fun _ => 0) then 1 else 0
  | x :: xs => addSite (copyLikelihood T pi x) (alignmentCoefficients T pi xs)

def directAlignmentLikelihood {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (alignment : List (Pattern q l)) (f : Fin e → ℝ) : ℝ :=
  (alignment.map (treeSiteLikelihood T pi f)).prod

def removeEquation {e : ℕ} (c : Exponent e) (a C D : Coefficients e) : ℝ :=
  (C c - ((degreeBox e 1).erase (fun _ => 0)).sum (fun z =>
    if ∀ i, z i ≤ c i then a z * D (exponentSub c z) else 0)) /
      a (fun _ => 0)

abbrev betaFunction := ProbabilityTheory.beta
abbrev betaDensity := ProbabilityTheory.betaPDFReal

def rising (a : ℝ) (n : ℕ) : ℝ := ∏ i : Fin n, (a + (i.val : ℝ))

def betaRatio (a b : ℝ) (i j : ℕ) : ℝ :=
  rising a i * rising b j / rising (a+b) (i+j)

def jointPrior {e : ℕ} (a b f : Fin e → ℝ) : ℝ :=
  ∏ j : Fin e, betaDensity (a j) (b j) (f j)

def mixtureDensity {e : ℕ} (m : ℕ) (C : Coefficients e) (a b f : Fin e → ℝ) : ℝ :=
  (degreeBox e m).sum fun c => C c *
    ∏ j : Fin e, betaRatio (a j) (b j) (c j) (m-c j) *
      betaDensity (a j + (c j : ℝ)) (b j + ((m-c j : ℕ) : ℝ)) (f j)

abbrev Resample (n m : ℕ) := Fin m → Fin n

def patternCount {n m d : ℕ} (site : Fin n → Fin d) (W : Resample n m) (x : Fin d) : ℕ :=
  (Finset.univ.filter fun j : Fin m => site (W j) = x).card

def replacements {n m d : ℕ} (site : Fin n → Fin d) (W V : Resample n m) : ℝ :=
  (∑ x : Fin d, |(patternCount site W x : ℝ) - (patternCount site V x : ℝ)|) / 2

def expectedReplacements {n m d : ℕ} (site : Fin n → Fin d) : ℝ :=
  (∑ W : Resample n m, ∑ V : Resample n m, replacements site W V) /
    (n : ℝ) ^ (2*m)

def refreshKernel {N Y : Type} (mu : N → ℝ) (posterior : N → Y → ℝ)
    (_current : N × Y) (next : N × Y) : ℝ :=
  mu next.1 * posterior next.1 next.2

def pathMass {N Y : Type} (mu : N → ℝ) (posterior : N → Y → ℝ) :
    (N × Y) → List (N × Y) → ℝ
  | _, [] => 1
  | current, next :: rest =>
    refreshKernel mu posterior current next * pathMass mu posterior next rest

end BranchBootstrapChallenge
