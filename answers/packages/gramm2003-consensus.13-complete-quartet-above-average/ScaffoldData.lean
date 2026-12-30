module
public import TensorBound
public import QuartetTrees

@[expose] public section
namespace CompleteQuartets
open Finset

abbrev Four (T : Type*) := T×T×T×T
abbrev Mask := Four Bool
abbrev Kind := Fin 5
abbrev Color := Fin 4
abbrev Position (h r : ℕ) := (Fin 4×Fin h) ⊕ Fin r

def at4 {T : Type*} (x : Four T) (i : Fin 4) : T := ![x.1,x.2.1,x.2.2.1,x.2.2.2] i
def map4 {T U : Type*} (f : T→U) (x : Four T) : Four U :=
  (f x.1,f x.2.1,f x.2.2.1,f x.2.2.2)
def tup4 {T : Type*} (f : Fin 4→T) : Four T := (f 0,f 1,f 2,f 3)
@[simp] theorem at_tup {T : Type*} (f : Fin 4→T) (i : Fin 4) : at4 (tup4 f) i=f i := by fin_cases i <;> rfl
@[simp] theorem tup_at {T : Type*} (x : Four T) : tup4 (at4 x)=x := rfl
@[simp] theorem at_map4 {T U : Type*} (f:T→U) (x:Four T) (i:Fin 4) :
    at4 (map4 f x) i=f (at4 x i) := by fin_cases i <;> rfl

def tag {h r : ℕ} : Position h r → Kind
  | .inl (a,_) => ⟨a.val,by omega⟩
  | .inr _ => 4

def signAt {h r : ℕ} (s : Four (Signs h)) : Position h r → Bool
  | .inl (a,i) => decide (i∈at4 s a)
  | .inr _ => false

def paint (a : Kind) (b : Bool) : Color :=
  if a=0 then (if b then 1 else 0)
  else if a=1 then (if b then 3 else 2)
  else if a=4 then 0 else (if b then 2 else 0)

def coat {h r : ℕ} (s : Four (Signs h)) (x : Position h r) := paint (tag x) (signAt s x)

def sgn (b : Bool) : ℤ := if b then 1 else -1
def productSign (b : Mask) := sgn b.1 * sgn b.2.1 * sgn b.2.2.1 * sgn b.2.2.2
def move (g : Mask) (t : Kind) (b : Bool) :=
  if hr : t.val<4 then xor b (at4 g ⟨t.val,hr⟩) else b

def changed (g : Mask) (k : Four Kind) (b : Mask) := tup4 (fun i=>paint (at4 k i) (move g (at4 k i) (at4 b i)))

def distinct4 {X : Type*} [DecidableEq X] (c : Four X) : Bool := decide ([c.1,c.2.1,c.2.2.1,c.2.2.2].Nodup)
def col (i : Color) : Bool := i=1 || i=3
def diag (i : Color) : Bool := i=1 || i=2

/-- Score of the column scaffold minus that of the diagonal scaffold for the
matching 01|23 on four labelled leaves of the indicated colours. -/
def contrast (c : Four Color) : ℤ :=
  if distinct4 c then (if col c.1 = col c.2.1 then 1 else 0)-(if diag c.1=diag c.2.1 then 1 else 0) else 0

def transversal (k : Four Kind) := distinct4 k && !([k.1,k.2.1,k.2.2.1,k.2.2.2].contains 4)
def ab (a b : Kind) := (a=0 && b=1) || (a=1 && b=0)
def coeff (k : Four Kind) : ℤ := if ab k.1 k.2.1 || ab k.2.2.1 k.2.2.2 then -2 else 1

def projected (k : Four Kind) (b : Mask) := ∑ g : Mask, productSign g * contrast (changed g k b)

end CompleteQuartets
