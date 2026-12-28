module

public import NearStack.ReduceDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

structure Ordinary (N : Network) (a b p : ℤ) : Prop where
  ne : a ≠ b
  la : a ∈ N.leaves
  lb : b ∈ N.leaves
  pa : rel N.arcs p a
  pb : rel N.arcs p b

structure CutFork (N : Network) (a b p g r c : ℤ) : Prop where
  distinct : [a,b,p,g,r,c].Nodup
  la : a ∈ N.leaves
  lb : b ∈ N.leaves
  pa : rel N.arcs p a
  pr : rel N.arcs p r
  gc : rel N.arcs g c
  gr : rel N.arcs g r
  rb : rel N.arcs r b
  ip : N.inDegree p = 1
  ig : N.inDegree g = 1
  ir : N.inDegree r = 2
  ic : N.inDegree c = 1
  op : N.outDegree p = 2
  og : N.outDegree g = 2
  or' : N.outDegree r = 1

end NearStackProof
