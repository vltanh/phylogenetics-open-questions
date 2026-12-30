module

public import ComparableLadder.Defs

@[expose] public section

namespace ComparableLadder

structure Trace where
  x : Bool
  y : Bool
  z : Bool
  d : Bool
  deriving DecidableEq, Repr

def nilT : Trace := ⟨false,false,false,false⟩

def pairT (l r : Trace) : Trace :=
  ⟨l.x || r.x, l.y || r.y, l.z || r.z,
    (l.x && l.y && r.z) || (r.x && r.y && l.z) || l.d || r.d⟩

def atomT (a b c i : ℕ) : Trace := ⟨i == a,i == b,i == c,false⟩

def traceT (a b c : ℕ) : Tree → Trace
  | .leaf i => atomT a b c i
  | .fork l r => pairT (traceT a b c l) (traceT a b c r)

def paint (a b c : ℕ) (ts : List Tree) (base : Trace) :=
  ts.foldr (fun t q => pairT (traceT a b c t) q) base

abbrev Deco := Slot → Trace → Trace

def applySlots (a b c : ℕ) (f : Extension) : Deco :=
  fun s => paint a b c (f s)

def traceSwitch (mirror : Bool) (a b c : ℕ) (D : Deco) (fromP fromS : Bool) : Trace :=
  let old (i : ℕ) := atomT a b c (if mirror then 3 - i else i)
  let u := D .uC (old 2)
  let s := pairT (D .sB (old 1)) (D .sU (if fromS then u else nilT))
  let v := D .vS s
  let t := pairT (D .tD (old 3)) (D .tU (if fromS then nilT else u))
  let p := pairT (D .pA (old 0)) (D .pV (if fromP then v else nilT))
  let q := pairT (D .qT t) (D .qV (if fromP then nilT else v))
  D .stem (pairT (D .rootP p) (D .rootQ q))

def found (mirror : Bool) (a b c : ℕ) (D : Deco) : Bool :=
  let T := traceSwitch mirror a b c D
  (T true true).d || (T true false).d || (T false true).d || (T false false).d

def extra (ts : List Tree) := ts.flatMap Tree.leaves

def probe (s : Slot) (a b c e : ℕ) : Deco :=
  fun j q => if j = s then pairT (atomT a b c e) q else q

def profile (m : Bool) (s : Slot) (e : ℕ) (x y : Fin 4) : Bool × Bool × Bool :=
  (found m x y e (probe s x y e e),
   found m x e y (probe s x e y e),
   found m y e x (probe s y e x e))

end ComparableLadder
