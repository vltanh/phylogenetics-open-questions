module

public import FourCycleCalibration.FullCollisionDefs

@[expose] public noncomputable section

open Finset

namespace FourCycleCalibration

/-- A balanced frequency is indexed by the first three characters. -/
abbrev Entry := DNABase × DNABase × DNABase

/-- Signed site statistic at a binary-group character. -/
def dnaSign (s x : DNABase) : ℝ := bitSign (s.1*x.1 + s.2*x.2)

def quartetSign (e : Entry) (x : Fin 4 → DNABase) : ℝ :=
  dnaSign e.1 (x 0) * dnaSign e.2.1 (x 1) * dnaSign e.2.2 (x 2) *
    dnaSign (e.1 + e.2.1 + e.2.2) (x 3)

/-- The input indexes log moments by frequencies (s,t,s+r,t+r) in a local leaf order. -/
abbrev Sweep := DNABase → DNABase → DNABase → ℝ

def delta (a b c : DNABase) (W : DNABase → DNABase → ℝ) : ℝ :=
  W a b + W b a + W c c + W 0 0 - W a a - W b b - W c 0 - W 0 c

def mixed (a b c : DNABase) (flip : Bool) (F : Sweep) : ℝ :=
  delta a b c fun i j => ∑ r, F i (if flip then i+j else j) r

def triangleFactor (g : ℝ) (A B C : DNABase → ℝ) (i j : DNABase) : ℝ :=
  g * A i * B (i+j) + (1-g) * A j * C (i+j)

/-- The input maps specify the log moments to read from the shared balanced table. -/
structure Scan (J : Type) where
  same : Fin 3 → Fin 3 → Entry
  probe : Fin 3 → J → DNABase → DNABase → DNABase → Entry
  chars : J → DNABase × DNABase × DNABase
  flip : J → Bool

def singleScore {J : Type} (R : Scan J) (Q : Entry → ℝ) (s : Fin 3) : ℝ :=
  Real.log (Q (R.same s 0)) - Real.log (Q (R.same s 1)) - Real.log (Q (R.same s 2))

def mixedScore {J : Type} (R : Scan J) (Q : Entry → ℝ) (s : Fin 3) (j : J) : ℝ :=
  mixed (R.chars j).1 (R.chars j).2.1 (R.chars j).2.2 (R.flip j)
    (fun u v r => Real.log (Q (R.probe s j u v r)))

inductive Profile where
  | bridge (split : Fin 3)
  | cycle (omitted : Fin 3)
  deriving DecidableEq

def Margin {J : Type} (gap : ℝ) (p : Profile) (S : Fin 3 → ℝ) (W : Fin 3 → J → ℝ) : Prop :=
  match p with
  | .cycle o => (∀ s, gap ≤ S s) ∧ ∀ s, s ≠ o → S s + gap ≤ S o
  | .bridge b => S b = 0 ∧ (∀ j, W b j = 0) ∧
      ∀ s, s ≠ b → gap ≤ S s ∨ ∃ j, 4*gap ≤ |W s j|

def Accepts {J : Type} (d : ℝ) (p : Profile) (S : Fin 3 → ℝ) (W : Fin 3 → J → ℝ) : Prop :=
  match p with
  | .cycle o => (∀ s, 3*d < S s) ∧ ∀ s, s ≠ o → S s < S o
  | .bridge b => |S b| ≤ 3*d ∧ ∀ j, |W b j| ≤ 32*d

def width (Q : Entry → ℝ) : ℝ := univ.inf' univ_nonempty Q

def Predicts {J : Type} (R : Scan J) (η : ℝ) (Q : Entry → ℝ) (p : Profile) : Prop :=
  2*η < width Q ∧ Accepts (η / (width Q - η)) p (singleScore R Q) (mixedScore R Q)

/-- Acceptance of a prefix requires a unique legal profile at every included quartet. -/
def CompleteAt {I J N : Type} (R : Scan J) (η : ℝ) (Q : I → Entry → ℝ)
    (decodes : Set I → (I → Profile) → N → Prop) (v : ℝ) (out : N) : Prop :=
  ∃ label : I → Profile, (∀ i, v ≤ width (Q i) → (Predicts R η (Q i) (label i) ∧
      (∀ q, Predicts R η (Q i) q → q = label i))) ∧
    decodes {i | v ≤ width (Q i)} label out

def observed {I Ω : Type} {k : ℕ} (X : I → Fin k → Ω → (Fin 4 → DNABase))
    (ω : Ω) (i : I) (e : Entry) : ℝ :=
  (∑ n, quartetSign e (X i n ω)) / k

/-- A complete prefix whose predecessors of strictly larger threshold are incomplete. -/
def FirstAt {I J N : Type} (R : Scan J) (η : ℝ) (Q : I → Entry → ℝ)
    (decodes : Set I → (I → Profile) → N → Prop) (v : ℝ) (out : N) : Prop :=
  (∃ i, width (Q i) = v) ∧ CompleteAt R η Q decodes v out ∧
    ∀ i, v < width (Q i) → ∀ x, ¬ CompleteAt R η Q decodes (width (Q i)) x

def descendants {E : Type} [Fintype E] (cut : E → Fin 4 → Bool)
    (root : DNABase) (z : E → DNABase) (i : Fin 4) : DNABase :=
  root + ∑ e, if cut e i then z e else 0

def active (s : Entry) (b : Fin 4 → Bool) : DNABase :=
  (if b 0 then s.1 else 0) +
  (if b 1 then s.2.1 else 0) +
  (if b 2 then s.2.2 else 0) +
  (if b 3 then s.1+s.2.1+s.2.2 else 0)

def edgeMean (w : DNABase → ℝ) (a : DNABase) : ℝ := ∑ z, w z * dnaSign a z

def displayedMoment {E : Type} [Fintype E] (cut : E → Fin 4 → Bool)
    (w : E → DNABase → ℝ) (s : Entry) : ℝ :=
  ∏ e, edgeMean (w e) (active s (cut e))

/-- Shifted log table of the proposed crossing in one of the tested orders. -/
def shifted {J : Type} (R : Scan J) (Q : Entry → ℝ) (s : Fin 3) (j : J) : Sweep :=
  fun u v r => Real.log (Q (R.probe s j u v r))

/-- An occupied triangle at an endpoint of the actual bridge, viewed in an order
where the proposed split pairs the first and third leaves. -/
def TriangleEnd (gap : ℝ) (a b c : DNABase) (flip : Bool) (F : Sweep) : Prop :=
  ∃ (L H : DNABase → DNABase → ℝ) (f h k A B C : DNABase → ℝ) (g u : ℝ),
    a+b = c ∧ A 0 = 1 ∧ B 0 = 1 ∧ C 0 = 1 ∧ 0 < A c ∧ A c ≤ A a ∧ A a ≤ A b ∧
    A b ≤ u ∧ u < 1 ∧ 0 < B c ∧ B c ≤ 1 ∧ 0 < C c ∧ C c ≤ 1 ∧ 0 < g ∧ g < 1 ∧
    gap ≤ g*(1-g)*min (B c) (C c)*(1-u)^2 ∧
    (∀ s t r, F s t r = L s t + H (s+t) (s+r)) ∧
    ∀ i j, L i (if flip then i+j else j) =
      Real.log (triangleFactor g A B C i j) + f i + h j + k (i+j)

def cycleResidual (a b c d g : ℝ) (v : ℝ) : ℝ := Real.log (fourthCore a b c d g) - Real.log v

/-- Population factorization hypotheses on a single quartet. -/
def Shape {J : Type} (R : Scan J) (Q : Entry → ℝ) (gap : ℝ) (p : Profile) : Prop :=
  match p with
  | .bridge b =>
    singleScore R Q b = 0 ∧
    (∀ j, (R.chars j).1 + (R.chars j).2.1 = (R.chars j).2.2 ∧
      ∃ U V : DNABase → DNABase → ℝ, ∀ s t r, shifted R Q b j s t r = U s r + V t r) ∧
    ∀ s, s ≠ b →
      (∃ H u : ℝ, 0 < H ∧ H ≤ u ∧ u < 1 ∧ gap ≤ 1-u^2 ∧
        singleScore R Q s = Real.log 1 - Real.log (H^2)) ∨
      ∃ j, TriangleEnd gap (R.chars j).1 (R.chars j).2.1 (R.chars j).2.2
        (R.flip j) (shifted R Q s j)
  | .cycle o =>
    ∃ a b c d g : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ 0 < c ∧ c ≤ 1 ∧
      0 < d ∧ d ≤ 1 ∧ 0 < g ∧ g < 1 ∧
      gap ≤ min (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2)) ∧
      singleScore R Q o = cycleResidual a b c d g (Z a b c d g) ∧
      ∀ s, s ≠ o → singleScore R Q s = cycleResidual a b c d g (X a b c d g) ∨
        singleScore R Q s = cycleResidual a b c d g (Y a b c d g)

end FourCycleCalibration
