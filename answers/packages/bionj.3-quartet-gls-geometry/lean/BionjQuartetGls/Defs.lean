import Mathlib

open scoped BigOperators

noncomputable section

namespace BionjQuartetGlsChallenge

abbrev Oppositions := Fin 3 → ℝ
abbrev Split := Fin 3
abbrev V2 := Fin 2 → ℝ
abbrev Distances := Fin 6 → ℝ

structure Sym2 where
  aa : ℝ
  ab : ℝ
  bb : ℝ

def determinant (m : Sym2) : ℝ := m.aa * m.bb - m.ab^2

def positiveDefinite (m : Sym2) : Prop := 0 < m.aa ∧ 0 < determinant m

def inverse (m : Sym2) : Sym2 :=
  ⟨m.bb / determinant m, -m.ab / determinant m, m.aa / determinant m⟩

def naturalPrecision : Sym2 := ⟨2, -1, 2⟩

def naturalCovariance (v : ℝ) : Sym2 := ⟨2*v, v, 2*v⟩

def bilinear (m : Sym2) (v w : V2) : ℝ :=
  m.aa * v 0 * w 0 + m.ab * (v 0 * w 1 + v 1 * w 0) + m.bb * v 1 * w 1

def contrasts (s : Oppositions) : V2 := ![s 1 - s 0, s 2 - s 0]

def centeredOppositions (v : V2) : Oppositions := ![0, v 0, v 1]

def ray : Split → V2 := ![![1, 1], ![-1, 0], ![0, -1]]

def bnWinner (x : V2) (s : Split) : Prop :=
  ∀ t, centeredOppositions x s ≤ centeredOppositions x t

def uniqueBionj (x : V2) (s : Split) : Prop :=
  ∀ t, t ≠ s → centeredOppositions x s < centeredOppositions x t

def varFitInternal (m : Sym2) (x : V2) (s : Split) : ℝ :=
  max 0 (bilinear m (ray s) x) / (2 * bilinear m (ray s) (ray s))

def improvement (m : Sym2) (x : V2) (s : Split) : ℝ :=
  (max 0 (bilinear m (ray s) x))^2 / bilinear m (ray s) (ray s)

def glsWinner (m : Sym2) (x : V2) (s : Split) : Prop :=
  ∀ t, improvement m x t ≤ improvement m x s

def uniqueGls (m : Sym2) (x : V2) (s : Split) : Prop :=
  ∀ t, t ≠ s → improvement m x t < improvement m x s

def profile (m : Sym2) (x : V2) (s : Split) (t : ℝ) : ℝ :=
  bilinear m (x - (2*t) • ray s) (x - (2*t) • ray s)

def oppositeSums (y : Distances) : Oppositions :=
  ![y 0 + y 5, y 1 + y 4, y 2 + y 3]

def contrastMatrix : Matrix (Fin 2) (Fin 6) ℝ :=
  !![-1, 1, 0, 0, 1, -1; -1, 0, 1, 1, 0, -1]

def pairLeaves : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def hasLeaf (p : Fin 6) (k : Fin 4) : Prop :=
  (pairLeaves p).1 = k ∨ (pairLeaves p).2 = k

instance (p : Fin 6) (k : Fin 4) : Decidable (hasLeaf p k) := by
  unfold hasLeaf
  infer_instance

def starCovariance (q : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := fun i j =>
  (∑ k, if hasLeaf i k ∧ hasLeaf j k then q k else 0) +
  if i = j then q (pairLeaves i).1 * q (pairLeaves i).2 else 0

def projected (C : Matrix (Fin 6) (Fin 6) ℝ) : Sym2 :=
  let R := contrastMatrix * C * contrastMatrix.transpose
  ⟨R 0 0, R 0 1, R 1 1⟩

def threeEqual (q : Fin 4 → ℝ) : Prop :=
  ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q i = q j ∧ q j = q k

def starX (w : Fin 4 → ℝ) : Distances := fun i =>
  w (pairLeaves i).1 + w (pairLeaves i).2

def exampleY : Distances := ![10, 21/2, 27/2, 27/2, 21/2, 10]

def exampleM : Sym2 := inverse (projected (starCovariance ![1, 2, 4, 8]))

def qScore (y : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ :=
  2*y i j - (∑ k, y i k) - ∑ k, y j k

def extendDistance (raw : Distances) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  ∑ p : Fin 6, if pairLeaves p = (i, j) ∨ pairLeaves p = (j, i) then raw p else 0

end BionjQuartetGlsChallenge
