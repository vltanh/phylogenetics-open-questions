module

public import TypeFourteen.DisplayDefs

@[expose] public noncomputable section
namespace TypeFourteen


/-- Split probabilities for a displayed quartet with internal survival w. -/
def cf (s : Fin 3) (w : ℝ) (t : Fin 3) : ℝ :=
  w/3 + if t = s then 1-w else 0

/-- Top labels a,b,c in reference order and a single bottom label.
Index 0 pairs it with a, index 1 with c and index 2 with b. -/
def tripleCF (z x y : ℝ) (t : Fin 3) : ℝ :=
  z * cf 0 x t + (1-z) * cf 1 y t

/-- A top pair and bottom labels i,j. Split 0 groups the top pair.
Split 1 pairs i with the first top label. -/
def pairCF (zi zj n u f : ℝ) (t : Fin 3) : ℝ :=
  zi*zj*cf 0 n t + (1-zi)*(1-zj)*cf 0 f t +
    zi*(1-zj)*cf 1 u t + (1-zi)*zj*cf 2 u t

/-- At one end of the path the pair opposite the isolated bottom label
has an additional internal survival factor. -/
def sideFactor (single : Fin 3) (w : ℝ) (i j : Fin 3) : ℝ :=
  if single = i ∨ single = j then 1 else w

structure Spine where
  z : Inheritance
  X : ℝ
  x : ℝ
  y : ℝ
  Y : ℝ
  near : Fin 3
  far : Fin 3
  k : ℝ
  h : ℝ

def openUnit (r : ℝ) : Prop := 0 < r ∧ r < 1

def physical (P : Spine) : Prop :=
  positive P.z ∧ openUnit P.X ∧ openUnit P.x ∧ openUnit P.y ∧ openUnit P.Y ∧
    openUnit P.k ∧ openUnit P.h ∧ P.near ≠ P.far

def reverseSpine (P : Spine) : Spine :=
  ⟨complement P.z, P.Y, P.y, P.x, P.X, P.far, P.near, P.h, P.k⟩

/-- Each component is a quartet probability contrast. -/
structure Contrast where
  L : Inheritance
  R : Inheritance
  J : Fin 3 → Fin 3 → ℝ

def probe (P : Spine) : Contrast :=
  let T := fun i => tripleCF (P.z i) P.x P.y
  let G := fun i j u v =>
    let n := u * sideFactor P.near P.k i j
    let f := P.Y * sideFactor P.far P.h i j
    let p := pairCF (P.z i) (P.z j) n v f
    p 0 - p 1
  ⟨fun i => T i 0 - T i 2, fun i => T i 1 - T i 2,
    fun i j => if i = j then 0 else
      G i j P.X (P.x*P.y) - G i j (P.X*P.x) P.y⟩

def direction (T : Contrast) : ℝ := T.J 0 1 * T.L 2 - T.J 2 1 * T.L 0

def singleton (T : Contrast) : Fin 3 :=
  if direction T < 0 then 0 else if 0 < direction T then 2 else 1

def area (l r : Inheritance) : ℝ :=
  (l 1-l 0)*(r 2-r 0) - (l 2-l 0)*(r 1-r 0)

end TypeFourteen
