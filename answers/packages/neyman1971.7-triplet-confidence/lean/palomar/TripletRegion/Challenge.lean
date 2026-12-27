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

namespace TripletRegionChallenge
open TripletRegion MeasureTheory Set Filter
open scoped BigOperators Topology Classical

theorem match_cells (o i : Taxon) (u a b : ℝ) :
    «matches» (probs o u a b) i=if i=o then pairMatch u b else pairMatch u a := by
  sorry

theorem normalization (o : Taxon) (u a b : ℝ) : ∑ i,probs o u a b i=1 := by
  sorry

theorem recover_fidelity (u c : ℝ) (hu : u<1) (hc : 0 ≤ c) :
    Real.sqrt ((pairMatch u c-u)/(1-u))=c := by
  sorry

theorem response_actual (u a b : ℝ) (hu : u<1) (hb : 0 ≤ b) :
    response (pairMatch u b) (pairMatch u a) u=
      triple u (pairMatch u b) (pairMatch u a) b := by
  sorry

theorem slope_endpoints (u b : ℝ) (hu : u<1) (hb : 0<b) :
    let H := pairMatch u b
    let A := 2*u+(1-2*u)*b
    let dA := 2*(1-b)-(1-2*u)*(1-b^2)/(2*b*(1-u))
    (H-A=-(1-b)*((1-u)*b+u)) ∧
    (H-A+(H-u)*dA=-(1-b)^2*((3-2*u)*b+2*u)/2) := by
  sorry

theorem response_decreases (H D : ℝ) (hD : 0<D) (hDH : D ≤ H) (hH : H<1) :
    StrictAntiOn (response H D) (Icc 0 (min D (1/2:ℝ))) := by
  sorry

theorem image_iff (p : Law) (hp : law p) : (∃ x : Param, x.good ∧ x.p=p) ↔ imageTest p := by
  sorry

theorem model_law (x : Param) (hx : x.good) : law x.p := by
  sorry

theorem population_identifies (x y : Param) (hx : x.good) (hy : y.good) (same : x.p=y.p) : x=y := by
  sorry

theorem infinite_limit (H D : ℝ) : response H D 0=D*Real.sqrt H := by
  sorry

theorem star_symmetry (o t : Taxon) (u a : ℝ) : probs o u a a=probs t u a a := by
  sorry

theorem zero_time_law (o : Taxon) (u a : ℝ) : ∀ i, «matches» (probs o u a 1) i=
    (if i=o then 1 else pairMatch u a) ∧ probs o u a 1 4=pairMatch u a := by
  sorry

theorem zero_rate_law (o : Taxon) (u : ℝ) : probs o u 1 1=![0,0,0,0,1] := by
  sorry

theorem coverage {N : ℕ} (p : Law) (hp : law p) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z p alpha then ∏ i,p (z i) else 0) ≤ alpha := by
  sorry

theorem parameter_coverage {N : ℕ} (x : Param) (hx : x.good) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z x.p alpha then ∏ i,x.p (z i) else 0) ≤ alpha := by
  sorry

theorem kl_contraction (n : Counts) (p : Law) (hp : law p) (alpha : ℝ)
    (ha : 0<alpha ∧ alpha<1) (pos : 0<∑ i,n i) (h : retain n alpha p) :
    KL (empirical n) p<Real.log ((((∑ i,n i)+4).choose 4:ℝ)/alpha)/(∑ i,n i) := by
  sorry

theorem stable_inverse (x : Param) (hx : x.good) (xs : ℕ → Param) (hs : ∀ n,(xs n).good)
    (h : Tendsto (fun n => lawDistance (xs n).p x.p) atTop (nhds 0)) :
    (∀ᶠ n in atTop,(xs n).o=x.o ∧ (xs n).s=x.s) ∧
    Tendsto (fun n => (xs n).rate) atTop (nhds x.rate) ∧
    Tendsto (fun n => (xs n).time) atTop (nhds x.time) := by
  sorry

theorem alphabet_projection (n : Counts) (alpha : ℚ) (ha : 0<alpha ∧ alpha<1) (o : Taxon) :
    ∃ I : List NatInterval, ∀ s, projected n alpha o s ↔ ∃ J∈I,J.mem s := by
  sorry

theorem pooled_upper (n : Counts) (Npos : 0<∑ i,n i) (o : Taxon) (p : Law) (hp : law p)
    (symm : ∀ i j,i≠o → j≠o → p (oddCell i)=p (oddCell j)) :
    likelihood n p ≤ likelihood n (pooled n o) := by
  sorry

theorem pooled_excludes (n : Counts) (o : Taxon) (alpha : ℝ) (p : Law)
    (cap : likelihood n p ≤ likelihood n (pooled n o)) (exclude : ¬retain n alpha (pooled n o)) :
    ¬retain n alpha p := by
  sorry

theorem conditional_split (p : Law) (hp : law p) (symm : p 2=p 3) (N m k : ℕ) :
    countEvent N p (fun n => n 2+n 3=m ∧ n 2=k)=
    countEvent N p (fun n => n 2+n 3=m)*fairMass m k := by
  sorry

theorem exact_tail_level (m : ℕ) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ k∈Finset.range (m+1), if twoSided m k ≤ alpha then fairMass m k else 0) ≤ alpha := by
  sorry

theorem wrong_split_consistency (p : Law) (hp : law p) (gap : p 2≠p 3)
    (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    Tendsto (fun N => countEvent N p (fun n => alpha<twoSided (n 2+n 3) (n 2)))
      atTop (nhds 0) := by
  sorry
end TripletRegionChallenge
