module

public import Mathlib

@[expose] public section

namespace LocusHeights

abbrev Term := ℕ × ℕ × ℤ
abbrev Poly := List Term

def key (t : Term) := (t.1,t.2.1)

def precedes (x y : Term) : Bool :=
  x.1 < y.1 || (x.1 == y.1 && x.2.1 ≤ y.2.1)

def Poly.mul (p q : Poly) : Poly :=
  p.flatMap fun i => q.map fun j => (i.1 + j.1,i.2.1 + j.2.1,i.2.2 * j.2.2)

def Poly.insert (t : Term) : Poly → Poly
  | [] => [t]
  | h :: tail =>
    if key t = key h then
      let sum := t.2.2 + h.2.2
      if sum = 0 then tail else (t.1,t.2.1,sum) :: tail
    else t :: h :: tail

def mergeTerms : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, x :: xs, y :: ys =>
    if precedes x y then x :: mergeTerms fuel xs (y :: ys)
    else y :: mergeTerms fuel (x :: xs) ys

def sortTerms : ℕ → Poly → Poly
  | 0, p => p
  | fuel + 1, p =>
    if p.length ≤ 1 then p else
      let half := p.length / 2
      mergeTerms p.length (sortTerms fuel (p.take half)) (sortTerms fuel (p.drop half))

def Poly.normalize (p : Poly) : Poly :=
  let nonzero := p.filter fun t => t.2.2 != 0
  (sortTerms nonzero.length nonzero).foldr Poly.insert []

noncomputable def Poly.eval (p : Poly) (a b : ℝ) : ℝ :=
  (p.map fun t => (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1).sum

noncomputable def matrixEval {n : ℕ} (A : Fin n → Fin n → Poly) (a b : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => Poly.eval (A i j) a b

noncomputable def vectorEval {n : ℕ} (v : Fin n → Poly) (a b : ℝ) :
    Fin n → ℝ := fun i => Poly.eval (v i) a b

def affine (c a b : ℤ) : Poly := [(0,0,c),(1,0,a),(0,1,b)]

end LocusHeights
