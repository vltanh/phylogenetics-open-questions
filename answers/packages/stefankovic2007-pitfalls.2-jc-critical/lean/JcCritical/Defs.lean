module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace JcCritical

abbrev Leaf := Fin 4
abbrev State := Fin 4
abbrev Pattern := Leaf → State
abbrev Topology := Fin 3
abbrev Law := Pattern → ℝ

def side (i : Topology) : Finset Leaf :=
  if i = 0 then {0, 1} else if i = 1 then {0, 2} else {0, 3}

noncomputable def jc (p : ℝ) (a b : State) : ℝ :=
  if a = b then 1 - 3 * p else p

noncomputable def jcDerivative (a b : State) : ℝ := if a = b then -3 else 1

noncomputable def direction (i : Leaf) : ℝ := if i = 0 ∨ i = 3 then 1 else -1

def rootState (i : Topology) (a b : State) (j : Leaf) : State :=
  if j ∈ side i then a else b

noncomputable def treeLaw (i : Topology) (p : Leaf → ℝ) (a : ℝ) : Law :=
  fun y => (∑ u : State, ∑ v : State, jc a u v *
    ∏ j : Leaf, jc (p j) (rootState i u v j) (y j)) / 4

noncomputable def equalFit (i : Topology) (p a : ℝ) : Law := treeLaw i (fun _ => p) a

noncomputable def dataLaw (C z beta : ℝ) : Law :=
  fun y => (∑ u : State, ∑ v : State, jc (beta * z) u v *
    ∑ S ∈ (Finset.univ : Finset Leaf).powerset.filter (fun S => S.card % 2 = 0),
      z ^ (S.card / 2) * ∏ j : Leaf,
        if j ∈ S then direction j * jcDerivative (rootState 0 u v j) (y j)
        else jc C (rootState 0 u v j) (y j)) / 4

noncomputable def star (C : ℝ) : Law := equalFit 0 C 0

noncomputable def commonTangent (C : ℝ) : Law :=
  fun y => deriv (fun p => equalFit 0 p 0 y) C

noncomputable def internalTangent (C : ℝ) (i : Topology) : Law :=
  fun y => deriv (fun a => equalFit i C a y) 0

noncomputable def mixedTangent (C : ℝ) : Law :=
  fun y => deriv (fun z => dataLaw C z 0 y) 0

noncomputable def inner (C : ℝ) (D E : Law) : ℝ := ∑ y, D y * E y / star C y

noncomputable def residual (C : ℝ) (i : Topology) : Law :=
  let w := commonTangent C
  let j := internalTangent C i
  fun y => j y - inner C j w / inner C w w * w y

noncomputable def normalSquare (C : ℝ) : ℝ := inner C (residual C 0) (residual C 0)
noncomputable def normalCross (C : ℝ) : ℝ := inner C (residual C 0) (residual C 1)
noncomputable def normalOffset (C : ℝ) (i : Topology) : ℝ :=
  inner C (mixedTangent C) (residual C i)

noncomputable def drift (C beta : ℝ) : Law :=
  fun y => beta * internalTangent C 0 y + mixedTangent C y

noncomputable def normalScore (C beta : ℝ) (i : Topology) : ℝ :=
  inner C (drift C beta) (residual C i)

noncomputable def leadingBeta (C : ℝ) : ℝ :=
  let r := C / (1 - 3 * C)
  (4 * (1 + 3 * r)^4 * (1 + 11 * r + 7 * r^2 + 13 * r^3)) /
    ((1 - r)^2 * (1 + r) * (1 + 4 * r + 46 * r^2 + 20 * r^3 + 57 * r^4))

noncomputable def rootDerivative (C : ℝ) : ℝ :=
  normalScore C (leadingBeta C) 0 * (normalSquare C - normalCross C) / normalSquare C

noncomputable def logScore (D Q : Law) : ℝ := ∑ y, D y * Real.log (Q y)

noncomputable def bestScore (D : Law) (i : Topology) : ℝ :=
  sSup {s | ∃ (p : Leaf → ℝ) (a : ℝ),
    (∀ j, 0 ≤ p j ∧ p j ≤ 1 / 4) ∧ 0 ≤ a ∧ a ≤ 1 / 4 ∧
    (∀ y, 0 < treeLaw i p a y) ∧ s = logScore D (treeLaw i p a)}

noncomputable def scoreEquation (C z beta : ℝ) (i : Topology) (p a : ℝ)
    (pendant : Bool) : ℝ :=
  ∑ y, dataLaw C z beta y *
    (if pendant then deriv (fun q => equalFit i q a y) p
     else deriv (fun b => equalFit i p b y) a) *
    ∏ w ∈ Finset.univ.erase y, equalFit i p a w

structure FitBranches where
  pendant : Topology → ℝ → ℝ → ℝ
  internal : Topology → ℝ → ℝ → ℝ

def crossingFit (C : ℝ) (F : FitBranches) : Prop :=
  ∀ i : Topology, i = 0 ∨ i = 2 →
    (AnalyticAt ℝ (fun x : ℝ × ℝ => F.pendant i x.1 x.2) (0, leadingBeta C) ∧
     AnalyticAt ℝ (fun x : ℝ × ℝ => F.internal i x.1 x.2) (0, leadingBeta C) ∧
     ∃ e : ℝ, 0 < e ∧ ∀ z beta : ℝ, |z| < e → |beta - leadingBeta C| < e →
       (z = 0 → F.pendant i z beta = C ∧ F.internal i z beta = 0) ∧
       ∀ j, scoreEquation C z beta i (F.pendant i z beta) (F.internal i z beta) j = 0)

noncomputable def profileTerm (C beta : ℝ) (i : Topology) : ℝ :=
  (inner C (drift C beta) (commonTangent C))^2 /
      (2 * inner C (commonTangent C) (commonTangent C)) +
    (max 0 (normalScore C beta i))^2 / (2 * normalSquare C)

noncomputable def normalizedEquation (C : ℝ) (F : FitBranches) (z beta : ℝ) : ℝ :=
  if z = 0 then profileTerm C beta 0 - profileTerm C beta 2 else
    (∑ y, dataLaw C z beta y * Real.log
      (equalFit 0 (F.pendant 0 z beta) (F.internal 0 z beta) y /
       equalFit 2 (F.pendant 2 z beta) (F.internal 2 z beta) y)) / z^2

noncomputable def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n f 0 / (n.factorial : ℝ)

noncomputable def truncation (beta : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, beta j * z^j

def inRange (C : ℝ) : Prop := 0 < C ∧ C < 1 / 4


noncomputable def doubleBase (r : ℝ) : ℝ := 2 * r^2 * (r^2 + 1)
noncomputable def singleBase (r : ℝ) : ℝ := r^2 * (r + 1)^2
noncomputable def doubleDifference (r : ℝ) : ℝ := (1-r)^2 * ((r+1)^2 + 4*r^2)
noncomputable def singleDifference (r : ℝ) : ℝ := 2*r*(1-r)^2*(r+1)

noncomputable def normalContrast (r : ℝ) : ℝ :=
  (12 * doubleDifference r ^ 2 / doubleBase r +
    48 * singleDifference r ^ 2 / singleBase r) / (4 * (1 + 3*r)^4)

noncomputable def mixedContrast (r : ℝ) : ℝ :=
  (12 * (4 * (1 + 3*r)^2) * doubleDifference r / doubleBase r +
    48 * (2 * (1 + 3*r)^2) * singleDifference r / singleBase r) / (4 * (1 + 3*r)^2)

namespace Benchmark

def alphabet : List ℕ := [0, 1, 2, 3]
def leafPairs : List (ℕ × ℕ) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def orbitRows : List (Array ℕ × ℚ) :=
  [(#[0,0,0,0], 4), (#[0,0,0,1], 12), (#[0,0,1,0], 12), (#[0,0,1,1], 12),
   (#[0,0,1,2], 24), (#[0,1,0,0], 12), (#[0,1,0,1], 12), (#[0,1,0,2], 24),
   (#[0,1,1,0], 12), (#[0,1,1,1], 12), (#[0,1,1,2], 24), (#[0,1,2,0], 24),
   (#[0,1,2,1], 24), (#[0,1,2,2], 24), (#[0,1,2,3], 24)]

def sum (indices : List ℕ) (f : ℕ → ℚ) : ℚ := (indices.map f).sum

def pendant (p : ℚ) (u v : ℕ) : ℚ := if u = v then 1 - 3*p else p
def tangent (u v : ℕ) : ℚ := if u = v then -3 else 1

def terms (pattern : Array ℕ) (split : List ℕ) (a b : ℕ)
    (change : ℕ → ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let parent j := if split.contains j then a else b
  let p j := pendant (1/8) (parent j) (pattern[j]!)
  let d j := change j * tangent (parent j) (pattern[j]!)
  let base := (alphabet.map p).prod
  let linear := sum alphabet fun i => d i * ((alphabet.filter (· != i)).map p).prod
  let quadratic := (leafPairs.map fun (i,j) =>
    d i * d j * ((alphabet.filter fun k => k != i && k != j).map p).prod).sum
  (base, linear, quadratic, (alphabet.map d).prod)

def coefficients (pattern : Array ℕ) (split : List ℕ) (p a : ℚ)
    (mixture : Bool) : ℚ × ℚ × ℚ :=
  let update : ℕ → ℚ := if mixture then (fun j => if j = 0 ∨ j = 3 then 1 else -1) else fun _ => p
  let row (u v : ℕ) :=
    let (base, linear, quadratic, fourth) := terms pattern split u v update
    let start : ℚ := if u = v then 1 else 0
    let stem := a * tangent u v
    if mixture then (start*base, start*quadratic + stem*base, start*fourth + stem*quadratic)
    else (start*base, start*linear + stem*base, start*quadratic + stem*linear)
  let total (pick : ℚ × ℚ × ℚ → ℚ) : ℚ := sum alphabet (fun u => sum alphabet (fun v => pick (row u v))) / 4
  (total Prod.fst, total (Prod.fst ∘ Prod.snd), total (Prod.snd ∘ Prod.snd))

def beta : ℚ := 1792 / 57
def firstSplit : List ℕ := [0,1]
def thirdSplit : List ℕ := [0,3]

structure Row where
  pattern : Array ℕ
  multiplicity : ℚ
  base : ℚ
  common : ℚ
  internal : ℚ
  drift : ℚ
  quadratic : ℚ

def rows (split : List ℕ) : List Row :=
  orbitRows.map fun (y,n) =>
    let (P,D,E) := coefficients y firstSplit 0 beta true
    let (_,W,_) := coefficients y split 1 0 false
    let (_,J,_) := coefficients y split 0 1 false
    ⟨y,n,P,W,J,D,E⟩

def inner (table : List Row) (u v : Row → ℚ) : ℚ :=
  (table.map fun row => row.multiplicity * u row * v row / row.base).sum

def fit (split : List ℕ) : ℚ × ℚ :=
  let table := rows split
  let ww := inner table Row.common Row.common
  let wj := inner table Row.common Row.internal
  let jj := inner table Row.internal Row.internal
  let wd := inner table Row.common Row.drift
  let jd := inner table Row.internal Row.drift
  let determinant := ww*jj-wj^2
  let p := (jj*wd-wj*jd)/determinant
  let a := (ww*jd-wj*wd)/determinant
  let cubic := (table.map fun row =>
    let (_,U,V) := coefficients row.pattern split p a false
    row.multiplicity * (
      (row.quadratic*U+(row.drift-U)*V)/row.base
      - row.drift*U^2/(2*row.base^2) + U^3/(3*row.base^2))).sum
  (cubic, a)

def criticalCoefficients : ℚ × ℚ :=
  let (first, a) := fit firstSplit
  let (third, _) := fit thirdSplit
  let r : ℚ := 1/5
  let contrast := 3*(r-1)^4*(57*r^4+20*r^3+46*r^2+4*r+1) /
    (2*r^2*(3*r+1)^4*(r^2+1))
  (beta, (third-first)/(a*contrast))

end Benchmark

end JcCritical
