module
public import Mathlib
@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
namespace PendantKernel

inductive Tree where | tip (x : Nat) | fork (a b : Tree)
  deriving DecidableEq, Inhabited

def leaves : Tree → List Nat
  | .tip x => [x]
  | .fork a b => leaves a++leaves b

def clades : Tree → List (Finset Nat)
  | .tip x => [{x}]
  | .fork a b => (leaves (.fork a b)).toFinset::(clades a++clades b)

def valid (V : Finset Nat) (t : Tree) := (leaves t).Nodup ∧ (leaves t).toFinset=V

abbrev Table := Finset Nat → Finset Nat

def apart (t : Tree) (q s : Finset Nat) := (clades t).any (fun c => q∩c=s ∨ q∩c=q\s)
def close (t : Tree) (a b c : Nat) := (clades t).any (fun s => a∈s ∧ b∈s ∧ c∉s)
def same (Q : Table) (q : Finset Nat) (a b : Nat) := (a∈Q q ↔ b∈Q q)

def wellFormed (V : Finset Nat) (Q : Table) := ∀ q∈V.powersetCard 4, Q q ⊆ q ∧ (Q q).card=2

def score (V : Finset Nat) (Q : Table) (t : Tree) (mult : Nat → Nat := fun _ => 1) :=
  ∑ q∈V.powersetCard 4, if apart t q (Q q) then 0 else ∏ i∈q,mult i

noncomputable def optimum (V : Finset Nat) (Q : Table) (mult : Nat → Nat := fun _ => 1) :=
  sInf {v : Nat | ∃ T, valid V T ∧ score V Q T mult=v}

def Certified (V M : Finset Nat) (Q : Table) (R : Tree) :=
  M ⊂ V ∧ 2≤M.card ∧ valid M R ∧
  (∀ q∈M.powersetCard 4, apart R q (Q q)=true) ∧
  (∀ a∈M, ∀ b∈M, ∀ c∈M, [a,b,c].Nodup → ∀ o∈V\M,
    (same Q {a,b,c,o} a b ↔ close R a b c=true)) ∧
  (∀ a∈M, ∀ b∈M, a≠b → ∀ x∈V\M, ∀ y∈V\M, x≠y → same Q {a,b,x,y} a b) ∧
  (∀ a∈M, ∀ b∈M, ∀ x∈V\M, ∀ y∈V\M, ∀ z∈V\M, [x,y,z].Nodup →
    (same Q {a,x,y,z} a x ↔ same Q {b,x,y,z} b x))

def candidate (V : Finset Nat) (Q : Table) (o a b : Nat) : Finset Nat :=
  {a,b} ∪ ((V\{o,a,b}).filter (fun x => ¬same Q {o,a,b,x} a b))

def rep (g : Finset Nat) := g.toList.min?.getD 0
def partition (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat)) :=
  groups.biUnion id=V ∧ (∀ g∈groups,g.Nonempty ∧ (g.card=1 ∨ ∃ R,Certified V g Q R)) ∧
    ∀ g∈groups, ∀ h∈groups, g≠h → Disjoint g h

def mass (groups : Finset (Finset Nat)) (r : Nat) :=
  ∑ g∈groups, if rep g=r then g.card else 0

structure Instance where
  taxa : Finset Nat
  data : Table
  budget : Nat

def yes (I : Instance) := ∃ t,valid I.taxa t ∧ score I.taxa I.data t≤I.budget

def kernel (h : Nat) (oracle : Instance → Bool) (Y N I : Instance) :=
  if I.taxa.card≤(I.budget+h-1)/h then I else if oracle I then Y else N

def distance (a b : List Nat) := (a.zip b).countP (fun p => p.1 != p.2)
def partnerLists : List (List (List Nat)) :=
  [[[0,0,0,1],[1,1,0,1],[2,3,0,1],[2,3,2,2],[2,3,3,3]],
   [[0,0,0,2],[1,0,3,2],[1,1,3,1],[1,3,3,3],[2,0,2,2]],
   [[0,0,0,3],[0,1,2,3],[0,3,3,3],[1,1,2,1],[2,1,2,2]]]
def graft (roots : Nat → Tree) : Tree → Tree
  | .tip x => roots x
  | .fork a b => .fork (graft roots a) (graft roots b)
end PendantKernel

namespace PendantKernelChallenge
open PendantKernel

theorem kernel_correct (h : Nat) (oracle : Instance → Bool) (Y N I : Instance)
    (yl : yes Y) (nl : ¬yes N) (ys : Y.taxa.card≤5) (ns : N.taxa.card≤5)
    (correct : (I.budget+h-1)/h<I.taxa.card → (oracle I=true ↔ yes I)) :
    (yes (kernel h oracle Y N I) ↔ yes I) ∧
      (kernel h oracle Y N I).taxa.card ≤ max 5 ((I.budget+h-1)/h) := by
  sorry

theorem recognition (V M : Finset Nat) (Q : Table) (R : PendantKernel.Tree) (wf : wellFormed V Q)
    (good : Certified V M Q R) :
    ∃ o∈V\M, ∃ a∈M, ∃ b∈M, a≠b ∧ candidate V Q o a b=M := by
  sorry

theorem graft_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → PendantKernel.Tree) (U : PendantKernel.Tree) (wf : wellFormed V Q) (good : partition V Q groups)
    (inputTree : valid (groups.image rep) U)
    (inner : ∀ g∈groups,valid g (roots (rep g)) ∧
      (g.card=1 ∨ Certified V g Q (roots (rep g)))) :
    valid V (graft roots U) ∧ score V Q (graft roots U)=score (groups.image rep) Q U (mass groups) := by
  sorry

theorem quotient_value (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (nonempty : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups) :
    optimum V Q=optimum (groups.image rep) Q (mass groups) := by
  sorry

theorem min_mul_cap (K a b : Nat) :
    min K (min K a*min K b)=min K (a*b) := by
  sorry

theorem cap_product (K : Nat) (s : List Nat) :
    min K ((s.map (min K)).prod)=min K s.prod := by
  sorry

theorem cap_sum (K : Nat) (a b : List Nat) (same : a.map (min K)=b.map (min K)) :
    min K a.sum=min K b.sum := by
  sorry

theorem deletion (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (k : Nat) (keep : Finset Nat → Finset Nat) (nonempty : V.Nonempty)
    (wf : wellFormed V Q) (good : partition V Q groups)
    (sizes : ∀ g∈groups,keep g⊆g ∧ (keep g).card=min g.card (k+1)) :
    min (k+1) (optimum V Q)=min (k+1) (optimum (groups.biUnion keep) Q) := by
  sorry

theorem sharp_words : (partnerLists.map (fun rows => (rows.map
    (distance [0,0,2,1])).mergeSort (·≤·))) =
    [[1,3,3,3,4],[2,2,3,3,4],[2,2,2,3,3]] := by
  sorry

theorem sharp_threshold (k : Nat) (pos : 0 < k) :
    ∃ (V M : Finset Nat) (Q : Table) (R : PendantKernel.Tree), wellFormed V Q ∧ Certified V M Q R ∧
      M.card=k+1 ∧ optimum V Q=k+1 ∧
      ∀ x∈M,optimum (V.erase x) Q=k := by
  sorry

end PendantKernelChallenge
