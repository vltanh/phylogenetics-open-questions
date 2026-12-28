module
public import TripletRegion.Main
public noncomputable section

namespace TripletRegionChallenge
open TripletRegion MeasureTheory Set Filter
open scoped BigOperators Topology Classical

theorem match_cells (o i : Taxon) (u a b : ℝ) :
    «matches» (probs o u a b) i=if i=o then pairMatch u b else pairMatch u a := by
  exact TripletRegion.match_cells o i u a b

theorem normalization (o : Taxon) (u a b : ℝ) : ∑ i,probs o u a b i=1 := by
  exact TripletRegion.normalization o u a b

theorem recover_fidelity (u c : ℝ) (hu : u<1) (hc : 0 ≤ c) :
    Real.sqrt ((pairMatch u c-u)/(1-u))=c := by
  exact TripletRegion.recover_fidelity u c hu hc

theorem response_actual (u a b : ℝ) (hu : u<1) (hb : 0 ≤ b) :
    response (pairMatch u b) (pairMatch u a) u=
      triple u (pairMatch u b) (pairMatch u a) b := by
  exact TripletRegion.response_actual u a b hu hb

theorem slope_endpoints (u b : ℝ) (hu : u<1) (hb : 0<b) :
    let H := pairMatch u b
    let A := 2*u+(1-2*u)*b
    let dA := 2*(1-b)-(1-2*u)*(1-b^2)/(2*b*(1-u))
    (H-A=-(1-b)*((1-u)*b+u)) ∧
    (H-A+(H-u)*dA=-(1-b)^2*((3-2*u)*b+2*u)/2) := by
  exact TripletRegion.slope_endpoints u b hu hb

theorem response_decreases (H D : ℝ) (hD : 0<D) (hDH : D ≤ H) (hH : H<1) :
    StrictAntiOn (response H D) (Icc 0 (min D (1/2:ℝ))) := by
  exact TripletRegion.response_decreases H D hD hDH hH

theorem image_iff (p : Law) (hp : law p) : (∃ x : Param, x.good ∧ x.p=p) ↔ imageTest p := by
  exact TripletRegion.image_iff p hp

theorem model_law (x : Param) (hx : x.good) : law x.p := by
  exact TripletRegion.model_law x hx

theorem population_identifies (x y : Param) (hx : x.good) (hy : y.good) (same : x.p=y.p) : x=y := by
  exact TripletRegion.population_identifies x y hx hy same

theorem infinite_limit (H D : ℝ) : response H D 0=D*Real.sqrt H := by
  exact TripletRegion.infinite_limit H D

theorem star_symmetry (o t : Taxon) (u a : ℝ) : probs o u a a=probs t u a a := by
  exact TripletRegion.star_symmetry o t u a

theorem zero_time_law (o : Taxon) (u a : ℝ) : ∀ i, «matches» (probs o u a 1) i=
    (if i=o then 1 else pairMatch u a) ∧ probs o u a 1 4=pairMatch u a := by
  exact TripletRegion.zero_time_law o u a

theorem zero_rate_law (o : Taxon) (u : ℝ) : probs o u 1 1=![0,0,0,0,1] := by
  exact TripletRegion.zero_rate_law o u

theorem coverage {N : ℕ} (p : Law) (hp : law p) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z p alpha then ∏ i,p (z i) else 0) ≤ alpha := by
  exact TripletRegion.coverage (N:=N) p hp alpha ha

theorem parameter_coverage {N : ℕ} (x : Param) (hx : x.good) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z x.p alpha then ∏ i,x.p (z i) else 0) ≤ alpha := by
  exact TripletRegion.parameter_coverage (N:=N) x hx alpha ha

theorem kl_contraction (n : Counts) (p : Law) (hp : law p) (alpha : ℝ)
    (ha : 0<alpha ∧ alpha<1) (pos : 0<∑ i,n i) (h : retain n alpha p) :
    KL (empirical n) p<Real.log ((((∑ i,n i)+4).choose 4:ℝ)/alpha)/(∑ i,n i) := by
  exact TripletRegion.kl_contraction n p hp alpha ha pos h

theorem stable_inverse (x : Param) (hx : x.good) (xs : ℕ → Param) (hs : ∀ n,(xs n).good)
    (h : Tendsto (fun n => lawDistance (xs n).p x.p) atTop (nhds 0)) :
    (∀ᶠ n in atTop,(xs n).o=x.o ∧ (xs n).s=x.s) ∧
    Tendsto (fun n => (xs n).rate) atTop (nhds x.rate) ∧
    Tendsto (fun n => (xs n).time) atTop (nhds x.time) := by
  exact TripletRegion.stable_inverse x hx xs hs h

theorem alphabet_projection (n : Counts) (alpha : ℚ) (ha : 0<alpha ∧ alpha<1) (o : Taxon) :
    ∃ I : List NatInterval, ∀ s, projected n alpha o s ↔ ∃ J∈I,J.mem s := by
  exact TripletRegion.alphabet_projection n alpha ha o

theorem pooled_upper (n : Counts) (Npos : 0<∑ i,n i) (o : Taxon) (p : Law) (hp : law p)
    (symm : ∀ i j,i≠o → j≠o → p (oddCell i)=p (oddCell j)) :
    likelihood n p ≤ likelihood n (pooled n o) := by
  exact TripletRegion.pooled_upper n Npos o p hp symm

theorem pooled_excludes (n : Counts) (o : Taxon) (alpha : ℝ) (p : Law)
    (cap : likelihood n p ≤ likelihood n (pooled n o)) (exclude : ¬retain n alpha (pooled n o)) :
    ¬retain n alpha p := by
  exact TripletRegion.pooled_excludes n o alpha p cap exclude

theorem conditional_split (p : Law) (hp : law p) (symm : p 2=p 3) (N m k : ℕ) :
    countEvent N p (fun n => n 2+n 3=m ∧ n 2=k)=
    countEvent N p (fun n => n 2+n 3=m)*fairMass m k := by
  exact TripletRegion.conditional_split p hp symm N m k

theorem exact_tail_level (m : ℕ) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ k∈Finset.range (m+1), if twoSided m k ≤ alpha then fairMass m k else 0) ≤ alpha := by
  exact TripletRegion.exact_tail_level m alpha ha

theorem wrong_split_consistency (p : Law) (hp : law p) (gap : p 2≠p 3)
    (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    Tendsto (fun N => countEvent N p (fun n => alpha<twoSided (n 2+n 3) (n 2)))
      atTop (nhds 0) := by
  exact TripletRegion.wrong_split_consistency p hp gap alpha ha
end TripletRegionChallenge
