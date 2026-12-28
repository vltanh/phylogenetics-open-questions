module

public import GTRQuarnets.Defs

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}

/-- Modes of the unswitched backbone and the weighted incoming channels. -/
structure Triangle (d : ℕ) where
  f : Spectrum d
  A : Spectrum d
  B : Spectrum d
  hf0 : f 0 = 1
  hf : ∀ h, h ≠ 0 → 0 < f h ∧ f h < 1
  hA : ∀ h, 0 < A h
  hB : ∀ h, 0 < B h
  weights : A 0 + B 0 = 1

namespace Triangle

abbrev m (p : Triangle d) := leftPair p.f p.A p.B
abbrev n (p : Triangle d) := rightPair p.f p.A p.B
abbrev U (p : Triangle d) := parentLeft p.f p.A p.B
abbrev V (p : Triangle d) := parentRight p.f p.A p.B
abbrev Z (p : Triangle d) := hybridArm p.f p.A p.B

/-- The normalized factor in a repeated-mode coefficient. -/
def ratio (p : Triangle d) (i : Mode d) : ℝ := (p.A i + p.B i) / p.Z i

def bounded (p : Triangle d) : Prop := ∀ i, p.A i + p.B i ≤ 1

end Triangle

def NoRepeated (C : Trinet d) : Prop :=
  ∀ i k, i ≠ 0 → k ≠ 0 → C i i k = 0

/-- Every one-coordinate contraction is the identity pairing. -/
def UnitPairs (T : Trinet d) : Prop :=
  (∀ i j, T i j 0 = if i = j then 1 else 0) ∧
  (∀ i k, T i 0 k = if i = k then 1 else 0) ∧
  (∀ j k, T 0 j k = if j = k then 1 else 0)

def Triangle.norm (p : Triangle d) (C : Trinet d) : Trinet d :=
  fun i j k => C i j k * (p.A k * p.f j + p.B k * p.f i) / (p.U i * p.V j * p.Z k)

def Cyclic (T : Trinet d) : Prop := ∀ i j k, T i j k = T k i j

/-- Contract matching modes on a path, including its attenuation. -/
def contract (L R : Trinet d) (b : Spectrum d) : Quarnet d :=
  fun i j k l => ∑ h, L i j h * b h * R k l h

/-- The normalized bridge for tied pair products acts as the identity. -/
def join (L R : Trinet d) : Quarnet d :=
  fun i j k l => ∑ h, L i j h * R k l h

/-- Necessary contractions across a candidate split ac|bd in pair-normalized coordinates. -/
def Across (T : Quarnet d) : Prop :=
  ∀ i j k l, T i j k l = ∑ h, T i h k 0 * T h j 0 l

def reverseLeaves (T : Trinet d) : Trinet d := fun i j h => T j i h

/-- Right side seen from a parent port, with the hybrid at the second leaf if late. -/
def Triangle.side (p : Triangle d) (C : Trinet d) (late : Bool) : Trinet d :=
  if late then (fun i j k => p.norm C k i j) else (fun i j k => p.norm C k j i)

/-- Population identity tested at the candidate cut ab|cd. -/
def EdgeTest (T : Quarnet d) : Prop :=
  ∀ i j k l, T i j k l = ∑ h, T i j h 0 * T h 0 k l / T h 0 h 0

def crossing (T : Quarnet d) : Quarnet d := fun i j k l => T i k j l

def flipRight (T : Quarnet d) : Quarnet d := fun i j k l => T i j l k

def UniqueEdge (T : Quarnet d) : Prop :=
  EdgeTest T ∧ ¬ EdgeTest (crossing T) ∧ ¬ EdgeTest (crossing (flipRight T))

/-- Pair attenuations in one mode of a cycle with hybrid z and backbone u,w,v. -/
def CyclePairs {Y : Type} (q : Y → Y → ℝ) (u w v z : Y) : Prop :=
  ∃ x y t b c A B : ℝ, 0 < x ∧ 0 < y ∧ 0 < t ∧
    0 < b ∧ b < 1 ∧ 0 < c ∧ c < 1 ∧ 0 < A ∧ 0 < B ∧
    q u w = x * y * b ∧ q w v = y * t * c ∧ q u v = x * t * b * c ∧
    q z u = x * (A + B * b * c) ∧ q z w = y * (A * b + B * c) ∧
    q z v = t * (A * b * c + B)

def Middle {Y : Type} (q : Y → Y → ℝ) (u w v z : Y) : Prop :=
  q z w * q u v < q z u * q w v ∧ q z w * q u v < q z v * q u w

/-- Spectrum of a path in the common stationary basis, or a positive modal arm. -/
structure Arm (d : ℕ) where
  val : Spectrum d
  unit : val 0 = 1
  pos : ∀ i, 0 < val i

namespace Arm

def strict (a : Arm d) : Prop := ∀ i, i ≠ 0 → a.val i < 1

def comp (a b : Arm d) : Arm d where
  val i := a.val i * b.val i
  unit := by rw [a.unit, b.unit, one_mul]
  pos i := mul_pos (a.pos i) (b.pos i)

def mix (a b : Arm d) (w : ℝ) (lo : 0 < w) (hi : w < 1) : Arm d where
  val i := w * a.val i + (1 - w) * b.val i
  unit := by rw [a.unit, b.unit]; ring
  pos i := add_pos (mul_pos lo (a.pos i)) (mul_pos (sub_pos.mpr hi) (b.pos i))

def scale (a b c e : Arm d) (T : Quarnet d) : Quarnet d :=
  fun i j k l => a.val i * b.val j * c.val k * e.val l * T i j k l

end Arm

def scaleThree (a b c : Arm d) (T : Trinet d) : Trinet d :=
  fun i j k => a.val i * b.val j * c.val k * T i j k

def recoverLeft (T : Trinet d) (h : Mode d) : ℝ :=
  Real.sqrt (T h h 0 * T h 0 h / T 0 h h)

def recoverRight (T : Trinet d) (h : Mode d) : ℝ :=
  Real.sqrt (T h h 0 * T 0 h h / T h 0 h)

def recoverLast (T : Trinet d) (h : Mode d) : ℝ :=
  Real.sqrt (T h 0 h * T 0 h h / T h h 0)

def StarTest (C T : Trinet d) : Prop :=
  ∀ i j k, T i j k = recoverLeft T i * recoverRight T j * recoverLast T k * C i j k

namespace Triangle

def observed (p : Triangle d) (C : Trinet d) (a b c : Arm d) : Trinet d :=
  fun i j k => a.val i * b.val j * c.val k * (C i j k * (p.A k * p.f j + p.B k * p.f i))

/-- Parent mixture in a common basis. -/
def ofChannels (u v w : Arm d) (hu : u.strict) (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    Triangle d where
  f := u.val
  A i := t * v.val i
  B i := (1 - t) * w.val i
  hf0 := u.unit
  hf i h := ⟨u.pos i, hu i h⟩
  hA i := mul_pos lo (v.pos i)
  hB i := mul_pos (sub_pos.mpr hi) (w.pos i)
  weights := by rw [v.unit, w.unit]; ring

end Triangle

def coeff (pi : X → ℝ) (phi : Mode d → X → ℝ) (g : X → ℝ) (i : Mode d) : ℝ :=
  ∑ x, pi x * g x * phi i x

def kernel (pi : X → ℝ) (phi : Mode d → X → ℝ) (a : Spectrum d) (x y : X) : ℝ :=
  ∑ i, phi i x * a i * (pi y * phi i y)

def act (K : X → X → ℝ) (g : X → ℝ) (x : X) : ℝ := ∑ y, K x y * g y

structure Rates (d : ℕ) where
  val : Spectrum d
  zero : val 0 = 0
  pos : ∀ i, i ≠ 0 → 0 < val i

def Rates.edge (r : Rates d) (t : ℝ) : Arm d where
  val i := Real.exp (-(r.val i) * t)
  unit := by simp [r.zero]
  pos _ := Real.exp_pos _

structure Paths (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  length : Ω → ℝ
  pos : ∀ i, 0 < weight i
  long : ∀ i, 0 < length i
  total : ∑ i, weight i = 1

variable {Ω : Type} [Fintype Ω]

def Paths.factor (p : Paths Ω) (x : ℝ) : ℝ :=
  ∑ s, p.weight s * Real.exp (-x * p.length s)

def Paths.pair (p : Paths Ω) (r : Rates d) : Spectrum d := fun i => p.factor (r.val i)

abbrev Law3 (X : Type) := X → X → X → ℝ
abbrev Law4 (X : Type) := X → X → X → X → ℝ

def moments3 (phi : Mode d → X → ℝ) (P : Law3 X) : Trinet d :=
  fun i j k => ∑ a, ∑ b, ∑ c, P a b c * phi i a * phi j b * phi k c

def moments4 (phi : Mode d → X → ℝ) (P : Law4 X) : Quarnet d :=
  fun i j k l => ∑ a, ∑ b, ∑ c, ∑ e, P a b c e * phi i a * phi j b * phi k c * phi l e

def starLaw (pi : X → ℝ) (U V W : X → X → ℝ) : Law3 X :=
  fun a b c => ∑ x, pi x * U x a * V x b * W x c

def mix3 (w : ℝ) (P Q : Law3 X) : Law3 X :=
  fun a b c => w * P a b c + (1 - w) * Q a b c

/-- The retained parent is the median of its switched tree. -/
def triangleLaw (pi : X → ℝ) (phi : Mode d → X → ℝ) (a b c u v w : Arm d)
    (t : ℝ) : Law3 X :=
  mix3 t
    (starLaw pi (kernel pi phi a.val) (kernel pi phi (b.comp u).val)
      (kernel pi phi (c.comp v).val))
    (starLaw pi (kernel pi phi (a.comp u).val) (kernel pi phi b.val)
      (kernel pi phi (c.comp w).val))

def independent4 (P Q : X → X → ℝ) : Law4 X := fun a b c e => P a b * Q c e

def mixture4 {S : Type} [Fintype S] (w : S → ℝ) (P : S → Law4 X) : Law4 X :=
  fun a b c e => ∑ s, w s * P s a b c e

def pairSignal (phi : Mode d → X → ℝ) (P : X → X → ℝ) (i j : Mode d) : ℝ :=
  ∑ a, ∑ b, P a b * phi i a * phi j b

/-- L and R assign a pair law to each state at the corresponding end of the cut. -/
def bridgeLaw (pi : X → ℝ) (K : X → X → ℝ) (L R : Law3 X) : Law4 X :=
  mixture4 pi (fun x => mixture4 (K x) (fun y => independent4 (L x) (R y)))

def portLaw (pi : X → ℝ) (L : Law3 X) : Law3 X := fun a b x => pi x * L x a b

end GTRQuarnets
