module

public import InheritanceMoments.LawDefs
public import InheritanceMoments.EpochDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

structure Atom (I : Type*) where
  left : I → ℕ
  right : I → ℕ
  coeff : ℝ
  exposure : ℝ

def atomValue {I : Type*} [Fintype I] (p : I → unitInterval) (a : Atom I) : ℝ :=
  a.coeff * Real.exp (-a.exposure) * monomial a.left a.right p

def joinAtom {I : Type*} (a b : Atom I) : Atom I :=
  ⟨a.left + b.left, a.right + b.right, a.coeff * b.coeff, a.exposure + b.exposure⟩

abbrev Layer (I S : Type*) := S → List (Atom I × S)

/-- A pulse transition records the parent flags for each possible routed state. -/
def routingLayer {I S : Type*} (choices : S → List ((I → ℕ) × (I → ℕ) × S)) : Layer I S :=
  fun s => (choices s).map fun e => (⟨e.1, e.2.1, 1, 0⟩, e.2.2)

def act {I S : Type*} [Fintype I] (p : I → unitInterval) (L : Layer I S)
    (v : S → ℝ) (s : S) : ℝ :=
  ((L s).map fun a => atomValue p a.1 * v a.2).sum

def runLayers {I S : Type*} [Fintype I] (p : I → unitInterval)
    (ls : List (Layer I S)) (root : S → ℝ) : S → ℝ := ls.foldr (act p) root

def extendLayer {I S : Type*} (L : Layer I S) (out : S → List (Atom I)) (s : S) :
    List (Atom I) :=
  (L s).flatMap fun a => (out a.2).map (joinAtom a.1)

def compileLayers {I S : Type*} (ls : List (Layer I S)) (root : S → ℝ) : S → List (Atom I) :=
  ls.foldr extendLayer (fun s => [⟨0, 0, root s, 0⟩])

abbrev Wave (S : Type*) := ℝ × ℝ × S

def liftWave {S : Type*} (L r : ℝ) (a : Wave S) : List (Wave S) :=
  let k := r * a.2.1 / (L - a.1)
  [(a.1, k, a.2.2), (L, -k, a.2.2)]

def waves {S : Type*} (E : Epoch S) : ℕ → S → List (Wave S)
  | 0, s => [(E.loss s, 1, s)]
  | n+1, s => (E.loss s, 1, s) :: (E.jumps s).flatMap
      (fun e => (waves E n e.2).flatMap (liftWave (E.loss s) e.1))

def readWave {S : Type*} (v : S → ℝ) (a : Wave S) : ℝ × ℝ :=
  (a.1, a.2.1 * v a.2.2)

def timeLayer {S : Type*} (I : Type*) (E : Epoch S) (n : ℕ) (t : ℝ) : Layer I S :=
  fun s => (waves E n s).map fun a => (⟨0, 0, a.2.1, a.1*t⟩, a.2.2)

end

end InheritanceMoments
