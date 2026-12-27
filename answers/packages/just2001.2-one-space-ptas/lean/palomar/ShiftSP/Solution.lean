module
public import ShiftSP.Menu
public section

namespace ShiftSPChallenge
open ShiftSP Finset
open scoped Classical
theorem metric {A C : Type} [Fintype C] (d : A → A → ℝ) (h : MetricCost d) :
    MetricCost (fun x y : C → A => ∑ c, d (x c) (y c)) :=
  ShiftSP.metric d h

theorem padColumn {A : Type} (w : ℕ → A) (n s i : ℕ) :
    pad w n s i = none ↔ ¬(s ≤ i ∧ i < s+n) :=
  ShiftSP.padColumn w n s i

theorem shiftId {A : Type} (w t : ℕ → A) (n s r : ℕ) (hn : 0 < n)
    (h : ∀ i, (pad w n s i = none ↔ pad t n r i = none)) : s = r :=
  ShiftSP.shiftId w t n s r hn h

theorem placements {A : Type} (w : ℕ → A) (n : ℕ) (i : Fin (n+1)) :
    (pad w n 0 i.val = none ↔ i.val = n) ∧
    (pad w n 1 i.val = none ↔ i.val = 0) :=
  ShiftSP.placements w n i

theorem compaction {A C : Type} {I : Type} [Fintype I] [LinearOrder I]
    (T : Finset C) (keep : Finset C) (sub : keep ⊆ T)
    (d : Option A → Option A → ℝ) (zero : d none none = 0) (x : I → C → Option A)
    (empty : ∀ c ∈ T, c ∉ keep → ∀ i, x i c = none) :
    (∑ i, ∑ j, if i < j then ∑ c ∈ keep, d (x i c) (x j c) else 0) =
      ∑ i, ∑ j, if i < j then ∑ c ∈ T, d (x i c) (x j c) else 0 :=
  ShiftSP.compaction T keep sub d zero x empty

theorem normalized {A C : Type} [Fintype A] [Fintype C]
    (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    {B : Type} [Fintype B] (σ : (C → A) → B) (w : ℝ) (hw : 0 ≤ w)
    {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]
    (eps : ℝ) (he : 0 < eps) (m : ℕ) (hm : 0 < m)
    (size : 256*((Fintype.card A : ℝ)*M^2+w^2) ≤ m*eps^2) (y : I → C → A) :
    let D := extra (vector d) σ w
    ∃ j : I, ∃ l : List I, l.length = m ∧ ∀ x : I → C → A,
      (∀ i, localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (y i)) →
      score D x ≤ (1+eps)*score D y :=
  ShiftSP.normalized d M h σ w hw eps he m hm size y

theorem center {I J : Type} [Fintype I] [Fintype J] (T : I → J → ℝ) :
    ∑ i, ShiftSP.sq (fun j => (Fintype.card I : ℝ)*T i j - ∑ k, T k j) ≤
      (Fintype.card I : ℝ)^2 * ∑ i, ShiftSP.sq (T i) :=
  ShiftSP.center T

theorem discrepancy {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (T : I → J → ℝ) (m : ℕ) :
    ∃ l : List I, l.length = m ∧
      ShiftSP.sq (fun j => (Fintype.card I : ℝ)*draw T l j - m*(∑ i, T i j)) ≤
        m*(Fintype.card I : ℝ)*(∑ i, ShiftSP.sq (T i)) :=
  ShiftSP.discrepancy T m

theorem sample {I J : Type} [Fintype I] [Fintype J] [Nonempty I] (T : I → J → ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ l : List I, l.length = m ∧
      (m:ℝ)*ShiftSP.sq (fun j => est T l j - ∑ i, T i j) ≤
        (Fintype.card I : ℝ)*(∑ i, ShiftSP.sq (T i)) :=
  ShiftSP.sample T m hm

theorem anchor {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) [Nonempty I] (y : I → X) :
    ∃ j, (Fintype.card I : ℝ) * (∑ i, rad D (y i) (y j)) ≤ 8 * score D y :=
  ShiftSP.anchor D K h y

theorem vectorBudget {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) (a : X) (y : I → X) :
    ∑ j, ShiftSP.sq (field D a y j) ≤ (Fintype.card I : ℝ)*K*∑ i, rad D (y i) a :=
  ShiftSP.vectorBudget D K h a y

theorem exactFuture {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) (a : X) (y : I → X) (i : I) (u : X) :
    predict D a (fun z => ∑ j, field D a y j z) i u = future D y i u :=
  ShiftSP.exactFuture D K h a y i u

theorem residual {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (a u v : X) (Z T : I × J → ℝ) (i : I) (r : ℝ) :
    2*r*((predict D a Z i v - predict D a T i v) -
      (predict D a Z i u - predict D a T i u)) ≤
    2*r^2*(rad D u a+rad D v a) + ShiftSP.sq (fun k => Z (i,k)-T (i,k)) :=
  ShiftSP.residual D a u v Z T i r

theorem step {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) (a : X) (Z : I × J → ℝ) (r : ℝ) (hr : 0 ≤ r) (x y : I → X) (i : I)
    (best : localCost D a Z r x i (x i) ≤ localCost D a Z r x i (y i)) :
    2*r*((past D x i (x i) + future D y i (x i)) -
        (past D x i (y i) + future D y i (y i))) ≤
      4*r^2*rad D (y i) a +
      ShiftSP.sq (fun k => Z (i,k) - ∑ j, field D a y j (i,k)) :=
  ShiftSP.step D K h a Z r hr x y i best

theorem comparison {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) (a : X) (Z : I × J → ℝ) (r : ℝ) (hr : 0 ≤ r) (x y : I → X)
    (best : ∀ i, localCost D a Z r x i (x i) ≤ localCost D a Z r x i (y i)) :
    2*r*(score D x - score D y) ≤
      4*r^2*(∑ i, rad D (y i) a) + ShiftSP.sq (fun z => Z z - ∑ j, field D a y j z) :=
  ShiftSP.comparison D K h a Z r hr x y best

theorem accuracy (n s eps K A E X Y : ℝ) (hn : 0 < n) (hs : 0 < s)
    (he : 0 < eps) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (star : n*A ≤ 8*Y) (sampleSize : 256*K ≤ s*eps^2)
    (energy : s*E ≤ n^2*K*A)
    (bound : 2*(eps*n/32)*(X-Y) ≤ 4*(eps*n/32)^2*A + E) :
    X ≤ (1+eps)*Y :=
  ShiftSP.accuracy n s eps K A E X Y hn hs he hk ha star sampleSize energy bound

theorem approx {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) [Nonempty I] (eps : ℝ) (he : 0 < eps)
    (m : ℕ) (hm : 0 < m) (size : 256*K ≤ m*eps^2) (y : I → X) :
    ∃ j : I, ∃ l : List I, l.length = m ∧ ∀ x : I → X,
      (∀ i, localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D (y j) (est (field D (y j) y) l)
        (eps*(Fintype.card I : ℝ)/32) x i (y i)) →
      score D x ≤ (1+eps)*score D y :=
  ShiftSP.approx D K h eps he m hm size y

theorem divergence {C A : Type} [Fintype C] [Fintype A] (d : C → A → A → ℝ) (x y : C → A) :
    rad (vector d) x y = 2*∑ c, unequal (x c) (y c) :=
  ShiftSP.divergence d x y

theorem price {C A : Type} [Fintype C] [Fintype A] (d : C → A → A → ℝ) (M : ℝ) (h : Table d M) (x y : C → A) :
    rad (vector d) x y ≤ 2*(vector d).cost x y :=
  ShiftSP.price d M h x y

theorem changeBound {C A : Type} [Fintype C] [Fintype A] (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    (a y : C → A) :
    ShiftSP.sq ((vector d).change a y) ≤ (Fintype.card A : ℝ)*M^2*rad (vector d) y a :=
  ShiftSP.changeBound d M h a y

theorem representation {C A : Type} [Fintype C] [Fintype A] (d : C → A → A → ℝ) (x a y : C → A) :
    ∑ k, (vector d).read x k * (vector d).change a y k =
      (vector d).cost x y - (vector d).cost x a :=
  ShiftSP.representation d x a y

theorem validTable {C A : Type} [Fintype C] [Fintype A] (d : C → A → A → ℝ) (M : ℝ) (h : Table d M) :
    Valid (vector d) ((Fintype.card A : ℝ)*M^2) :=
  ShiftSP.validTable d M h

theorem indicator {C A B : Type} [Fintype C] (σ : (C → A) → B) (x y : C → A) :
    unequal (σ x) (σ y) ≤ ∑ c, unequal (x c) (y c) :=
  ShiftSP.indicator σ x y

theorem validFee {C A B : Type} [Fintype C] [Fintype A] [Fintype B] (d : C → A → A → ℝ) (M : ℝ) (h : Table d M)
    (σ : (C → A) → B) (w : ℝ) (hw : 0 ≤ w) :
    Valid (extra (vector d) σ w) ((Fintype.card A : ℝ)*M^2 + w^2) :=
  ShiftSP.validFee d M h σ w hw

theorem observed {I J X : Type} [Fintype I] [LinearOrder I] (D : Code X J) (a : X) (y z : I → X) (l : List I)
    (agree : ∀ i ∈ l, y i = z i) :
    est (field D a y) l = est (field D a z) l :=
  ShiftSP.observed D a y z l agree

theorem menu {I J X : Type} [Fintype I] [Fintype J] [LinearOrder I] (D : Code X J) (K : ℝ) (h : Valid D K) [Nonempty I] (eps : ℝ) (he : 0 < eps)
    (m : ℕ) (hm : 0 < m) (size : 256*K ≤ m*eps^2) (allowed : I → X → Prop)
    (y : I → X) (hy : ∀ i, allowed i (y i)) :
    ∃ a, (∃ j, allowed j a) ∧ ∃ l : List I, l.length = m ∧
      ∀ z : I → X, (∀ i ∈ l, z i = y i) → ∀ x : I → X,
      (∀ i u, allowed i u → localCost D a (est (field D a z) l)
        (eps*(Fintype.card I : ℝ)/32) x i (x i) ≤
        localCost D a (est (field D a z) l) (eps*(Fintype.card I : ℝ)/32) x i u) →
      score D x ≤ (1+eps)*score D y :=
  ShiftSP.menu D K h eps he m hm size allowed y hy

end ShiftSPChallenge
