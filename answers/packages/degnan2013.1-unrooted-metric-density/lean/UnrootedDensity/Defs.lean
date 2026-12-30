module

public import Mathlib

@[expose] public section

/-!
A plane binary shape indexes the coordinates of a labelled tree.
Heights assign a real value to each internal vertex. Edges include
pendant edges. Suppressing the root replaces its incident edges by
their sum.
-/

namespace UnrootedDensity
noncomputable section

inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq, Repr

def leafCount : Shape → ℕ
  | .leaf => 1
  | .fork L R => leafCount L + leafCount R

def nodeCount : Shape → ℕ
  | .leaf => 0
  | .fork L R => 1 + nodeCount L + nodeCount R

def edgeCount : Shape → ℕ
  | .leaf => 0
  | .fork L R => 2 + edgeCount L + edgeCount R

def Heights : Shape → Type
  | .leaf => Unit
  | .fork L R => ℝ × (Heights L × Heights R)

def LeafValues : Shape → Type
  | .leaf => ℝ
  | .fork L R => LeafValues L × LeafValues R

def Edges : Shape → Type
  | .leaf => Unit
  | .fork L R => (ℝ × Edges L) × (ℝ × Edges R)

abbrev Unrooted (L R : Shape) := ℝ × (Edges L × Edges R)

def zeroLeaves : (T : Shape) → LeafValues T
  | .leaf => (0 : ℝ)
  | .fork L R => (zeroLeaves L, zeroLeaves R)

def top : (T : Shape) → LeafValues T → Heights T → ℝ
  | .leaf, a, _ => a
  | .fork _ _, _, h => h.1

def topOffset : (T : Shape) → LeafValues T → ℝ
  | .leaf, a => a
  | .fork _ _, _ => 0

def encode : (T : Shape) → LeafValues T → Heights T → Edges T
  | .leaf, _, _ => ()
  | .fork L R, a, h =>
      ((h.1 - top L a.1 h.2.1, encode L a.1 h.2.1),
       (h.1 - top R a.2 h.2.2, encode R a.2 h.2.2))

def decode : (T : Shape) → LeafValues T → Edges T → Heights T
  | .leaf, _, _ => ()
  | .fork L R, a, b =>
      (b.1.1 + top L a.1 (decode L a.1 b.1.2),
       decode L a.1 b.1.2, decode R a.2 b.2.2)

def unroot (L R : Shape) (a : LeafValues (.fork L R))
    (h : Heights (.fork L R)) : Unrooted L R :=
  (2 * h.1 - top L a.1 h.2.1 - top R a.2 h.2.2,
   encode L a.1 h.2.1, encode R a.2 h.2.2)

def reroot (L R : Shape) (a : LeafValues (.fork L R))
    (b : Unrooted L R) : Heights (.fork L R) :=
  let x := decode L a.1 b.2.1
  let y := decode R a.2 b.2.2
  ((b.1 + top L a.1 x + top R a.2 y) / 2, x, y)

def correct : (T : Shape) → LeafValues T → Edges T → Edges T
  | .leaf, _, _ => ()
  | .fork L R, a, b =>
      ((b.1.1 + topOffset L a.1, correct L a.1 b.1.2),
       (b.2.1 + topOffset R a.2, correct R a.2 b.2.2))

def correctUnrooted (L R : Shape) (a : LeafValues (.fork L R))
    (b : Unrooted L R) : Unrooted L R :=
  (b.1 + topOffset L a.1 + topOffset R a.2,
   correct L a.1 b.2.1, correct R a.2 b.2.2)

/-- One positive mutation rate and one offset for each internal event,
constant on a population and time cell. -/
def affine : (T : Shape) → Heights T → Heights T → Heights T → Heights T
  | .leaf, _, _, _ => ()
  | .fork L R, r, c, h =>
      (r.1 * h.1 + c.1,
       affine L r.2.1 c.2.1 h.2.1, affine R r.2.2 c.2.2 h.2.2)

def unaffine : (T : Shape) → Heights T → Heights T → Heights T → Heights T
  | .leaf, _, _, _ => ()
  | .fork L R, r, c, h =>
      ((h.1 - c.1) / r.1,
       unaffine L r.2.1 c.2.1 h.2.1, unaffine R r.2.2 c.2.2 h.2.2)

def PositiveRates : (T : Shape) → Heights T → Prop
  | .leaf, _ => True
  | .fork L R, r => 0 < r.1 ∧ PositiveRates L r.2.1 ∧ PositiveRates R r.2.2

def rateProduct : (T : Shape) → Heights T → ℝ
  | .leaf, _ => 1
  | .fork L R, r => r.1 * rateProduct L r.2.1 * rateProduct R r.2.2

def rateChart (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (h : Heights (.fork L R)) : Unrooted L R :=
  unroot L R a (affine (.fork L R) r c h)

def rateDecode (L R : Shape) (a : LeafValues (.fork L R))
    (r c : Heights (.fork L R)) (b : Unrooted L R) : Heights (.fork L R) :=
  unaffine (.fork L R) r c (reroot L R a b)

/-- Natural-number determinant/cofactor messages. `D` is the free-subtree
pivot product. `E` is the product after adjoining a parent stem. -/
def DE : Shape → ℕ × ℕ
  | .leaf => (1, 1)
  | .fork L R =>
      let d := (DE L).1 * (DE R).2 + (DE L).2 * (DE R).1
      (d, d + (DE L).2 * (DE R).2)

def D (T : Shape) : ℕ := (DE T).1
def E (T : Shape) : ℕ := (DE T).2
noncomputable def conductance (T : Shape) : ℝ := (D T : ℝ) / (E T : ℝ)

noncomputable def stemEnergy : (T : Shape) → ℝ → Heights T → ℝ
  | .leaf, s, _ => s ^ 2
  | .fork L R, s, h =>
      (s - h.1) ^ 2 + stemEnergy L h.1 h.2.1 + stemEnergy R h.1 h.2.2

noncomputable def freeEnergy : (T : Shape) → Heights T → ℝ
  | .leaf, _ => 0
  | .fork L R, h => stemEnergy L h.1 h.2.1 + stemEnergy R h.1 h.2.2

noncomputable def stemResidual : (T : Shape) → ℝ → Heights T → ℝ
  | .leaf, _, _ => 0
  | .fork L R, s, h =>
      let p := 1 + conductance L + conductance R
      p * (h.1 - s / p) ^ 2 +
        stemResidual L h.1 h.2.1 + stemResidual R h.1 h.2.2

noncomputable def stemPivotProduct : Shape → ℝ
  | .leaf => 1
  | .fork L R => (1 + conductance L + conductance R) *
      stemPivotProduct L * stemPivotProduct R

noncomputable def freePivotProduct : Shape → ℝ
  | .leaf => 1
  | .fork L R => (conductance L + conductance R) *
      stemPivotProduct L * stemPivotProduct R

noncomputable def jacobian (L R : Shape) : ℝ :=
  2 * Real.sqrt ((D L : ℝ) * (D R : ℝ))

noncomputable def cellJacobian (L R : Shape) (r : Heights (.fork L R)) : ℝ :=
  jacobian L R * rateProduct (.fork L R) r

def squaredEdges : (T : Shape) → Edges T → ℝ
  | .leaf, _ => 0
  | .fork L R, b => b.1.1 ^ 2 + squaredEdges L b.1.2 +
      b.2.1 ^ 2 + squaredEdges R b.2.2

def squaredUnrooted (L R : Shape) (b : Unrooted L R) : ℝ :=
  b.1 ^ 2 + squaredEdges L b.2.1 + squaredEdges R b.2.2

instance heightsMeasurable : (T : Shape) → MeasurableSpace (Heights T)
  | .leaf => inferInstanceAs (MeasurableSpace Unit)
  | .fork L R => by
      letI := heightsMeasurable L
      letI := heightsMeasurable R
      exact inferInstanceAs (MeasurableSpace (ℝ × (Heights L × Heights R)))

instance edgesMeasurable : (T : Shape) → MeasurableSpace (Edges T)
  | .leaf => inferInstanceAs (MeasurableSpace Unit)
  | .fork L R => by
      letI := edgesMeasurable L
      letI := edgesMeasurable R
      exact inferInstanceAs (MeasurableSpace ((ℝ × Edges L) × (ℝ × Edges R)))

open Matrix

/-- Internal coordinates in preorder, starting with the top event. -/
def Nodes : Shape → Type
  | .leaf => Empty
  | .fork L R => Unit ⊕ Nodes L ⊕ Nodes R

instance nodesFintype : (T : Shape) → Fintype (Nodes T)
  | .leaf => inferInstanceAs (Fintype Empty)
  | .fork L R => by
    letI := nodesFintype L
    letI := nodesFintype R
    exact inferInstanceAs (Fintype (Unit ⊕ Nodes L ⊕ Nodes R))

instance nodesDecidableEq : (T : Shape) → DecidableEq (Nodes T)
  | .leaf => inferInstanceAs (DecidableEq Empty)
  | .fork L R => by
    letI := nodesDecidableEq L
    letI := nodesDecidableEq R
    exact inferInstanceAs (DecidableEq (Unit ⊕ Nodes L ⊕ Nodes R))

def coordinates : (T : Shape) → (Nodes T → ℝ) → Heights T
  | .leaf, _ => ()
  | .fork L R, x =>
    (x (.inl ()), coordinates L (fun i => x (.inr (.inl i))),
      coordinates R (fun i => x (.inr (.inr i))))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def block (p : ℝ) (w : ι → ℝ) (v : κ → ℝ) : Unit ⊕ ι ⊕ κ → ℝ :=
  Sum.elim (fun _ => p) (Sum.elim w v)

def headRow : (T : Shape) → Nodes T → ℝ
  | .leaf => 0
  | .fork _ _ => block 1 0 0

/-- Rows of the rooted encoding, with the two child edges before descendants. -/
def Branches : Shape → Type
  | .leaf => Empty
  | .fork L R => Bool ⊕ Branches L ⊕ Branches R

instance branchesFintype : (T : Shape) → Fintype (Branches T)
  | .leaf => inferInstanceAs (Fintype Empty)
  | .fork L R => by
    letI := branchesFintype L
    letI := branchesFintype R
    exact inferInstanceAs (Fintype (Bool ⊕ Branches L ⊕ Branches R))

def edgeRows : (T : Shape) → Branches T → Nodes T → ℝ
  | .leaf => fun i => nomatch (show Empty from i)
  | .fork L R => Sum.elim
      (fun b => if b then block 1 0 (-headRow R) else block 1 (-headRow L) 0)
      (Sum.elim (fun i => block 0 (edgeRows L i) 0) (fun i => block 0 0 (edgeRows R i)))

/-- The first row gives the sum of the two edges incident to the suppressed root. -/
def edgeMatrix (L R : Shape) :
    Matrix (Unit ⊕ Branches L ⊕ Branches R) (Nodes (.fork L R)) ℝ :=
  of (Sum.elim (fun _ => block 2 (-headRow L) (-headRow R))
    (Sum.elim (fun i => block 0 (edgeRows L i) 0) (fun i => block 0 0 (edgeRows R i))))

def flatten : (T : Shape) → Heights T → Nodes T → ℝ
  | .leaf, _ => 0
  | .fork L R, h => block h.1 (flatten L h.2.1) (flatten R h.2.2)

end
end UnrootedDensity
