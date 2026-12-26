module
public import Mathlib.Tactic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace QuartetWidth

/-- Bags expanded by directional representative taxa. -/
def replaceBag {V A : Type*} [DecidableEq A] (bag : Finset V)
    (representatives : V → Finset A) : Finset A := bag.biUnion representatives

/-- Representatives are the least taxon in their directional component. -/
def IsLeastTaxon (a : ℕ) (component : Finset ℕ) : Prop :=
  a ∈ component ∧ ∀ b ∈ component, a ≤ b

/-- A binarized tree decomposition. States are binary topologies; local
    predicates encode assigned quartets and links compare separator restrictions.
    The Boolean table semantics does not require a decision oracle. -/
inductive Bags (S : Type*) where
  | leaf (localOK : S → Bool)
  | fork (localOK : S → Bool) (left right : Bags S) (lm rm : S → S → Bool)

def accepts {S : Type*} (states : List S) : Bags S → S → Bool
  | .leaf ok, s => ok s
  | .fork ok l r lm rm, s =>
      ok s && states.any (fun u => lm s u && accepts states l u) &&
        states.any (fun u => rm s u && accepts states r u)

/-- A legal assignment to every individual bag, including actual witnesses
    at both children of each decomposition node. -/
inductive Assignment {S : Type*} : Bags S → S → Prop where
  | leaf (ok : S → Bool) (s : S) (h : ok s = true) : Assignment (.leaf ok) s
  | fork (ok : S → Bool) (l r : Bags S) (lm rm : S → S → Bool)
      (s u v : S) (h : ok s = true) (hu : lm s u = true) (hv : rm s v = true)
      (left : Assignment l u) (right : Assignment r v) :
      Assignment (.fork ok l r lm rm) s

/-- Edge insertion count for unrooted binary states on a labelled bag. -/
def stateCount : ℕ → ℕ
  | 0 => 1
  | n+1 => if n < 3 then 1 else (2*n-3)*stateCount n

end QuartetWidth
-- END SHARED DEFINITIONS
