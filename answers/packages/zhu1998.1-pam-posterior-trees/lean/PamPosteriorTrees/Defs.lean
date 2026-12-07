module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace PamPosteriorTrees

def MassLaw {K : Type*} [Fintype K] (m : K → ℝ) : Prop :=
  (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1

noncomputable def coordinateMarginal {I K : Type*} [Fintype I] [Fintype K]
    (q : (I → K) → ℝ) (i : I) (a : K) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x i = a), q x

noncomputable def absoluteRisk {I K : Type*} [Fintype I] [Fintype K]
    (val : K → ℝ) (p : I → K → ℝ) (α d : I → ℝ) : ℝ :=
  ∑ i, α i * ∑ a, p i a * |d i - val a|

noncomputable def riskLine {K : Type*} [Fintype K] (val p : K → ℝ)
    (cut : Option K) (d : ℝ) : ℝ := by
  classical
  exact ∑ x, p x * if ∃ a, cut = some a ∧ val x ≤ val a then d - val x else val x - d

noncomputable def treePaths {I E : Type*} (path : I → Finset E) (w : E → ℝ) (i : I) : ℝ :=
  ∑ e ∈ path i, w e

abbrev QState (K : Type*) := Fin 3 → Bool → K

def firstLeaf (i : Fin 3) (side : Bool) : Fin 4 :=
  if side then ![2, 1, 1] i else 0

def secondLeaf (i : Fin 3) (side : Bool) : Fin 4 :=
  if side then ![3, 3, 2] i else ![1, 2, 3] i

def triangle (a b c : ℝ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

def hasTriangles (d : QState ℝ) : Prop :=
  triangle (d 0 false) (d 1 false) (d 2 true) ∧
  triangle (d 0 false) (d 1 true) (d 2 false) ∧
  triangle (d 0 true) (d 1 false) (d 2 false) ∧
  triangle (d 0 true) (d 1 true) (d 2 true)

noncomputable def blockSums {K : Type*} (val : K → ℝ) (x : QState K) (i : Fin 3) : ℝ :=
  val (x i false) + val (x i true)

def hasSplit (z : Fin 3 → ℝ) : Option (Fin 3) → Prop
  | none => ∀ i, z i = z 0
  | some s => (∀ j ≠ s, z s < z j) ∧ ∀ i ≠ s, ∀ j ≠ s, z i = z j

def fourPoint (z : Fin 3 → ℝ) : Prop :=
  ∃ s, hasSplit z s

noncomputable def treeQuartet (s : Fin 3) (pendant : Fin 4 → ℝ)
    (internal : ℝ) (i : Fin 3) (side : Bool) : ℝ :=
  pendant (firstLeaf i side) + pendant (secondLeaf i side) + (if i = s then 0 else internal)

def Additive (d : QState ℝ) : Prop :=
  ∃ s pendant internal, (∀ i, 0 ≤ pendant i) ∧ 0 ≤ internal ∧ d = treeQuartet s pendant internal

noncomputable def quartetMarginal {K : Type*} [Fintype K] (q : QState K → ℝ)
    (i : Fin 3) (side : Bool) (a : K) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x i side = a), q x

def Joint {K : Type*} [Fintype K] (p : QState (K → ℝ)) (q : QState K → ℝ) : Prop :=
  MassLaw q ∧ quartetMarginal q = p

def Coherent {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (q : QState K → ℝ) : Prop :=
  Joint p q ∧ ∀ x, 0 < q x → Additive (fun i b => val (x i b))

noncomputable def sumStates {K : Type*} [Fintype K] (val : K → ℝ) : Finset (Fin 3 → ℝ) := by
  classical
  exact Finset.univ.image (blockSums val)

noncomputable def sumPush {K : Type*} [Fintype K] (val : K → ℝ)
    (q : QState K → ℝ) (z : Fin 3 → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => blockSums val x = z), q x

noncomputable def blockMass {K : Type*} [Fintype K] (val : K → ℝ)
    (X : K → K → ℝ) (z : ℝ) : ℝ := by
  classical
  exact ∑ ab ∈ Finset.univ.filter (fun ab : K × K => val ab.1 + val ab.2 = z), X ab.1 ab.2

noncomputable def sumMarginal {K : Type*} [Fintype K] (val : K → ℝ)
    (Y : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (t : ℝ) : ℝ := by
  classical
  exact ∑ z ∈ (sumStates val).filter (fun z => z i = t), Y z

def Reduced {K : Type*} [Fintype K] (val : K → ℝ) (p : QState (K → ℝ))
    (X : Fin 3 → K → K → ℝ) (Y : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ i a b, 0 ≤ X i a b) ∧
  (∀ i a, (∑ b, X i a b) = p i false a) ∧
  (∀ i b, (∑ a, X i a b) = p i true b) ∧
  (∀ z, 0 ≤ Y z) ∧
  (∀ z, 0 < Y z → z ∈ sumStates val ∧ fourPoint z) ∧
  (∑ z ∈ sumStates val, Y z) = 1 ∧
  ∀ i t, blockMass val (X i) t = sumMarginal val Y i t

def UniversalTriangles {K : Type*} (val : K → ℝ) (p : QState (K → ℝ)) : Prop :=
  ∀ x : QState K, (∀ i b, 0 < p i b (x i b)) → hasTriangles (fun i b => val (x i b))

noncomputable def splitMass {K : Type*} [Fintype K] (val : K → ℝ)
    (q : QState K → ℝ) (s : Option (Fin 3)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => hasSplit (blockSums val x) s), q x

noncomputable def splitFromSums {K : Type*} [Fintype K] (val : K → ℝ)
    (Y : (Fin 3 → ℝ) → ℝ) (s : Option (Fin 3)) : ℝ := by
  classical
  exact ∑ z ∈ (sumStates val).filter (fun z => hasSplit z s), Y z

noncomputable def demoVal (b : Bool) : ℝ := if b then 30 else 20

noncomputable def demoMarginals (i : Fin 3) (_ : Bool) (b : Bool) : ℝ :=
  if i = 2 then (if b then 1 else 0) else (if b then 3/4 else 1/4)

def lowMask (low : Finset (Fin 3 × Bool)) (i : Fin 3) (side : Bool) : Bool :=
  decide ((i, side) ∉ low)

noncomputable def equalMixture (states : Fin 4 → QState Bool) (q : QState Bool) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i => states i = q)).card : ℝ) / 4

noncomputable def firstDemo : QState Bool → ℝ :=
  equalMixture ![lowMask {(0, false), (0, true)}, lowMask {(1, false)},
    lowMask {(1, true)}, lowMask ∅]

noncomputable def secondDemo : QState Bool → ℝ :=
  equalMixture ![lowMask {(1, false), (1, true)}, lowMask {(0, false)},
    lowMask {(0, true)}, lowMask ∅]

noncomputable def meanDemoVal (j : Fin 3) : ℝ := ![20, 21, 28] j

def meanDemoAtom (s i : Fin 3) : Fin 3 :=
  if s = i then 0 else if s = 1 then 1 else 2

noncomputable def meanDemoMass (s : Fin 3) : ℝ := if s = 1 then 4/5 else 1/10

noncomputable def meanDemoMarginal (i : Fin 3) (x : Fin 3) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => meanDemoAtom s i = x), meanDemoMass s

end PamPosteriorTrees
