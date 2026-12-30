module

public import ThreeStateBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

def mixture (q u v : K) := q*u + (1-q)*v

def splitP (a b q u v : K) : Mat K 5 :=
  !![1-a, a*q*u, a*q*(1-u), a*(1-q)*v, a*(1-q)*(1-v);
     b, 1-b, 0, 0, 0;
     b, 0, 1-b, 0, 0;
     b, 0, 0, 1-b, 0;
     b, 0, 0, 0, 1-b]

def splitStart (a b q u v : K) : Vec K 5 :=
  ![b/(a+b), a*q*u/(a+b), a*q*(1-u)/(a+b),
    a*(1-q)*v/(a+b), a*(1-q)*(1-v)/(a+b)]

def duplicate (p : Vec K 3) : Vec K 5 :=
  ![p 0, p 1, p 2, p 1, p 2]

def pool (x : Vec K 5) : Vec K 3 :=
  ![x 0, x 1+x 3, x 2+x 4]

def taggedLaw (z : Params K) (q u v : K) (ys : List Bool) :=
  prob (splitStart z.a z.b q u v) (splitP z.a z.b q u v) (duplicate z.p) ys

def entryPosterior (q u v L H : K) :=
  q * (u*L + (1-u)*H) / (mixture q u v * L + (1-mixture q u v) * H)

def feasible [LinearOrder K] (q w l u j v : K) : Prop :=
  ∃ x y, l ≤ x ∧ x ≤ u ∧ j ≤ y ∧ y ≤ v ∧ mixture q x y = w

end ThreeStateBlocks
