module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal strings and greedy non-overlapping return gaps. -/

namespace RTDMosaic

abbrev Base := Fin 4

namespace Base
@[simp] def A : Base := 0
@[simp] def C : Base := 1
@[simp] def G : Base := 2
@[simp] def T : Base := 3
end Base

abbrev DNA := List Base

def «prefix» : DNA → DNA → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => decide (a = b) && «prefix» u v

def literalStarts (s w : DNA) : List ℕ :=
  (List.range s.length).filter fun p => «prefix» w (s.drop p)

def greedyFrom (k ready : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if ready ≤ p then p :: greedyFrom k (p + k) ps
    else greedyFrom k ready ps

def returnGaps (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | p :: q :: ps => (q - (p + k)) :: returnGaps k (q :: ps)

def literalReturns (s w : DNA) : List ℕ :=
  if w = [] then [] else
    returnGaps w.length (greedyFrom w.length 0 (literalStarts s w))

def returnHistogram (s w : DNA) : Multiset ℕ := (literalReturns s w : Multiset ℕ)

abbrev Observation (K : ℕ) := (k : Fin (K + 1)) → (Fin k.val → Base) → Multiset ℕ

def observe (K : ℕ) (s : DNA) : Observation K :=
  fun _ w => returnHistogram s (List.ofFn w)

abbrev Moments := ℕ × ℕ × ℕ

namespace Moments
@[simp] def count (m : Moments) : ℕ := m.1
@[simp] def total (m : Moments) : ℕ := m.2.1
@[simp] def squares (m : Moments) : ℕ := m.2.2
end Moments

def moments (gaps : List ℕ) : Moments :=
  ⟨gaps.length, gaps.sum, (gaps.map fun x => x*x).sum⟩

def addGap (g : ℕ) (m : Moments) : Moments :=
  ⟨m.count + 1, m.total + g, m.squares + g*g⟩

def addMoments (a b : Moments) : Moments :=
  ⟨a.count + b.count, a.total + b.total, a.squares + b.squares⟩

def mean (m : Moments) : ℚ := (m.total : ℚ) / m.count

def variance (m : Moments) : ℚ := (m.squares : ℚ) / m.count - mean m ^ 2

def suffixSummary (k ready : ℕ) (ps : List ℕ) : Moments :=
  moments (returnGaps k (greedyFrom k ready ps))

def train (L : ℕ) (runs : List ℕ) : DNA :=
  List.replicate L Base.C ++ runs.flatMap
    (fun a => List.replicate a Base.A ++ List.replicate L Base.C)

def parentP : DNA := train 5 [5,5,6,5,6,5]
def parentQ : DNA := train 5 [5,6,5,6,5,5]
def mosaic : DNA := train 5 [5,5,6,6,5,5]

def window (s : DNA) (p k : ℕ) : DNA := (s.drop p).take k

def simpleWord (w : DNA) : Prop :=
  ∃ a b : ℕ, w = List.replicate a Base.A ++ List.replicate b Base.C ∨
    w = List.replicate a Base.C ++ List.replicate b Base.A

def offset (d : ℕ) (ps : List ℕ) : List ℕ := ps.map (d + ·)
def interval (b n : ℕ) : List ℕ := offset b (List.range n)

def progression (b q k : ℕ) : List ℕ := (List.range q).map (fun j => b+j*k)
def rawRun (n k : ℕ) : List ℕ := if k ≤ n then interval 0 (n-k+1) else []

def lastPos : List ℕ → ℕ
  | [] => 0
  | [p] => p
  | _ :: q :: ps => lastPos (q :: ps)

def formulaA (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  Multiset.replicate (as.map (fun a => a/k-1)).sum 0 +
    (as.dropLast.map (fun a => L+a%k) : Multiset ℕ)

def formulaC (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  Multiset.replicate ((as.length+1)*(L/k-1)) 0 +
    (as.map (fun a => a+L%k) : Multiset ℕ)

def formulaCA (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  (as.dropLast.map (fun a => a+L-k) : Multiset ℕ)

def formulaAC (L k : ℕ) (as : List ℕ) : Multiset ℕ :=
  (as.tail.map (fun a => a+L-k) : Multiset ℕ)

def SameRunData (as bs : List ℕ) : Prop :=
  (as : Multiset ℕ) = (bs : Multiset ℕ) ∧
  (as.tail : Multiset ℕ) = (bs.tail : Multiset ℕ) ∧
  (as.dropLast : Multiset ℕ) = (bs.dropLast : Multiset ℕ)

def ShortEqual (K : ℕ) (s t : DNA) : Prop :=
  ∀ w : DNA, w.length ≤ K → returnHistogram s w = returnHistogram t w

def pRuns (s t : ℕ) : List ℕ := [s,s,t,s,t,s]
def qRuns (s t : ℕ) : List ℕ := [s,t,s,t,s,s]
def rRuns (s t : ℕ) : List ℕ := [s,s,t,t,s,s]

def familyP (K : ℕ) : DNA := train K (pRuns K (K+1))
def familyQ (K : ℕ) : DNA := train K (qRuns K (K+1))
def familyR (K : ℕ) : DNA := train K (rRuns K (K+1))

def prefixP (K : ℕ) : DNA := train K [K,K,K+1]
def prefixQ (K : ℕ) : DNA := train K [K,K+1,K]
def suffixP (K : ℕ) : DNA := [K,K+1,K].flatMap
  (fun a => List.replicate a Base.A ++ List.replicate K Base.C)
def suffixQ (K : ℕ) : DNA := [K+1,K,K].flatMap
  (fun a => List.replicate a Base.A ++ List.replicate K Base.C)

end RTDMosaic
