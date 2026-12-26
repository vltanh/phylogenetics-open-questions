module
public import Mathlib
@[expose] public noncomputable section
namespace TripletRegion
open scoped BigOperators Classical
abbrev Taxon := Fin 3
abbrev Cell := Fin 5
abbrev Counts := Cell → ℕ
abbrev Law := Cell → ℝ
def pairMatch (u c : ℝ) := u+(1-u)*c^2
def triple (u H D b : ℝ) := u*H+(D-u)*(2*u+(1-2*u)*b)
def response (H D u : ℝ) := triple u H D (Real.sqrt ((H-u)/(1-u)))
def oddCell (i : Taxon) : Cell :=
  ⟨i.val+1, Nat.succ_lt_succ (i.isLt.trans (Nat.lt_succ_self 3))⟩
def probs (o : Taxon) (u a b : ℝ) : Law :=
  let H := pairMatch u b
  let D := pairMatch u a
  let J := triple u H D b
  ![1-H-2*D+2*J,(if o=0 then H else D)-J,(if o=1 then H else D)-J,
    (if o=2 then H else D)-J,J]
def «matches» (p : Law) (i : Taxon) := p (oddCell i)+p 4
@[ext] structure Param where
  o : Taxon
  s : ℕ
  a : ℝ
  b : ℝ
def Param.good (x : Param) := 2 ≤ x.s ∧ 0<x.a ∧ x.a<x.b ∧ x.b<1
def Param.p (x : Param) := probs x.o (x.s:ℝ)⁻¹ x.a x.b
def Param.rate (x : Param) := -(1-(x.s:ℝ)⁻¹)*Real.log x.a
def Param.time (x : Param) := Real.log x.b/Real.log x.a
def law (p : Law) := (∀ i,0 ≤ p i) ∧ ∑ i,p i=1
def imageTest (p : Law) := ∃ o : Taxon, ∃ s : ℕ, ∃ H D : ℝ, 2 ≤ s ∧
  let u := (s:ℝ)⁻¹
  u<D ∧ D<H ∧ H<1 ∧ (∀ i,«matches» p i=(if i=o then H else D)) ∧ response H D u=p 4

def empirical (n : Counts) : Law := fun i => (n i:ℝ)/(∑ j,n j)
def likelihood (n : Counts) (p : Law) := ∏ i,p i^n i
def countv (v : List Cell) : Counts := fun i => v.count i
def predictive (n : Counts) : ℝ := (24*∏ i,(n i).factorial:ℕ)/(((∑ i,n i)+4).factorial:ℝ)
def retain (n : Counts) (alpha : ℝ) (p : Law) := alpha*predictive n<likelihood n p
def bad {N : ℕ} (z : Fin N → Cell) (p : Law) (alpha : ℝ) :=
  ∃ m ≤ N, ¬retain (countv ((List.ofFn z).take m)) alpha p
def KL (q p : Law) := ∑ i, if q i=0 then (0:ℝ) else q i*Real.log (q i/p i)
def lawDistance (p q : Law) := ∑ i,|p i-q i|
def compactified (u : ℝ) := u=0 ∨ ∃ s : ℕ, 2 ≤ s ∧ u=(s:ℝ)⁻¹

def pooled (n : Counts) (o : Taxon) : Law := fun i =>
  if i=0 ∨ i=4 ∨ i=oddCell o then empirical n i
  else ((∑ k : Taxon, if k=o then 0 else (n (oddCell k):ℝ))/(2*(∑ j,n j)))
def projected (n : Counts) (alpha : ℝ) (o : Taxon) (s : ℕ) :=
  2 ≤ s ∧ ∃ a b : ℝ, 0<a ∧ a<b ∧ b<1 ∧ retain n alpha (probs o (s:ℝ)⁻¹ a b)
structure NatInterval where
  lo : ℕ
  hi : Option ℕ
def NatInterval.mem (I : NatInterval) (s : ℕ) := I.lo ≤ s ∧ I.hi.elim True (s ≤ ·)

def fairMass (m k : ℕ) : ℝ := (m.choose k:ℝ)/2^m
def twoSided (m k : ℕ) : ℝ :=
  min 1 (2*∑ j∈Finset.range (min k (m-k)+1),fairMass m j)
def typeMass (n : Counts) (p : Law) :=
  (((∑ i,n i).factorial:ℝ)/(∏ i,((n i).factorial:ℝ)))*likelihood n p
def typeGrid (N : ℕ) := (Finset.univ : Finset (Cell → Fin (N+1))).filter
  (fun v => ∑ i,(v i).val=N)
def countEvent (N : ℕ) (p : Law) (event : Counts → Prop) [DecidablePred event] : ℝ :=
  ∑ v∈typeGrid N, if event (fun i => (v i).val) then typeMass (fun i => (v i).val) p else 0
end TripletRegion
