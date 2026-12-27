module

public import TypeFourteen.InverseDefs

@[expose] public noncomputable section
namespace TypeFourteen


/-- Two top leaves in reference order. -/
structure Quintet where
  z : Inheritance
  X : ℝ
  x : ℝ
  Y : ℝ
  near : Fin 3
  far : Fin 3
  k : ℝ
  h : ℝ

def validQ (P : Quintet) : Prop :=
  positive P.z ∧ openUnit P.X ∧ openUnit P.x ∧ openUnit P.Y ∧
  openUnit P.k ∧ openUnit P.h ∧ P.near ≠ P.far

def soloNear (P : Quintet) (i : Fin 3) : ℝ := if i = P.near then P.k else 1

def soloFar (P : Quintet) (i : Fin 3) : ℝ := if i = P.far then P.h else 1

def nextIdx : Fin 3 → Fin 3 := ![1,2,0]
def lastIdx : Fin 3 → Fin 3 := ![2,0,1]

/-- Signal for pairing a single top leaf with bottom i.
U and W are the survivals to the inner near and far ports. -/
def solo (P : Quintet) (U W : ℝ) (i : Fin 3) : ℝ :=
  let j := nextIdx i
  let l := lastIdx i
  (1-P.z i)*P.z j*P.z l*(1-U*soloNear P i) +
    P.z i*(1-P.z j)*(1-P.z l)*(1-W*soloFar P i) +
    leftMass P.z*(1-soloNear P i) + rightMass P.z*(1-soloFar P i)

def addBackground (s : Inheritance) : Inheritance :=
  fun i => s i + (1 - ∑ j, s j)/3

structure QData where
  mixedGap : Fin 3 → Fin 3 → ℝ
  G : Fin 3 → Fin 3 → ℝ
  first : Inheritance
  second : Inheritance

/-- Quartet marginals for a five-label network. -/
def smallData (P : Quintet) : QData :=
  let f := fun i j => pairCF (P.z i) (P.z j) (P.X*sideFactor P.near P.k i j) P.x
    (P.Y*sideFactor P.far P.h i j)
  ⟨fun i j => if i=j then 0 else f i j 1 - f i j 2,
    fun i j => if i=j then 0 else f i j 0 - f i j 1,
    addBackground (solo P P.X (P.x*P.Y)), addBackground (solo P (P.X*P.x) P.Y)⟩

def delta (T : QData) (i : Fin 3) : ℝ := T.first i - T.second i

def UGap (T : QData) : ℝ := T.G 1 2 - T.G 0 2

def VGap (T : QData) : ℝ := T.G 0 1 - T.G 0 2

def homogeneous (P : Quintet) : Prop := ∀ i j, P.z i = P.z j

end TypeFourteen
