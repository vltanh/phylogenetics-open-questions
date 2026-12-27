module

public import FixedTierMixing.RouteDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

abbrev ArcBag := Multiset (ℕ × ℕ)

def arc (u v : ℕ) : ArcBag := {(u,v)}

inductive Directed (A : ArcBag) : ℕ → ℕ → Prop
  | refl (x) : Directed A x x
  | next {x y z} (pre : Directed A x y) (last : (y,z) ∈ A) : Directed A x z

/-- The head and tail multisets fix the indegrees and outdegrees.
Vertex zero is the stem tip. -/
structure TreeOn (H T : Multiset ℕ) (A : ArcBag) : Prop where
  heads : A.map Prod.snd = H
  tails : A.map Prod.fst = T
  nodup : H.Nodup
  root : 0 ∉ H
  reach : ∀ u v, (u,v) ∈ A → Directed A 0 v

/-- Prune the child s of t, suppress t on p to d, then subdivide q to c. -/
inductive TailEdit : ArcBag → ArcBag → Prop
  | atHost (A : ArcBag) (p t s d q c : ℕ) :
      TailEdit (A + arc p t + arc t s + arc t d + arc q c)
        (A + arc p d + arc q t + arc t s + arc t c)

def bump (v t : ℕ) (z : ℕ) : ℕ := if z = v then t else z

def redirect (A : ArcBag) (v t : ℕ) : ArcBag :=
  A.map fun e => (e.1,bump v t e.2)

def grow (A : ArcBag) (v t a : ℕ) : ArcBag :=
  redirect A v t + arc t v + arc t a

/-- Grow an ordered pair of trees. The first insertion changes a single host edge,
and subsequent insertions use the same child in both trees. -/
inductive CoordinateChange : ArcBag → ArcBag → Prop
  | split (A : ArcBag) (p c q d t a : ℕ) :
      CoordinateChange (A + arc p t + arc t c + arc q d + arc t a)
        (A + arc p c + arc q t + arc t d + arc t a)
  | later {A B} (w : CoordinateChange A B) (v t a : ℕ) :
      CoordinateChange (grow A v t a) (grow B v t a)

/-- A realization of the tree body within an ambient move graph. -/
def TailAction {V : Type*} (N : V → Finset V) (H T : Multiset ℕ) (J : ArcBag → V) : Prop :=
  ∀ A B, TreeOn H T A → TreeOn H T B → TailEdit A B → J A = J B ∨ J B ∈ N (J A)

end FixedTierMixing
