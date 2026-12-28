module
public import ResetClock.Evidence
public section

namespace ResetClockChallenge
open ResetClock Finset
open scoped Classical
theorem kernel {a : ℝ} {q : Vec} (ha : 0 ≤ a) (hb : a ≤ 1) (hq : Prob q) (i : Base) :
    Prob (rowK a q i) :=
  ResetClock.kernel ha hb hq i

theorem propagate (a : ℝ) {p : Vec} (q : Vec) (hp : Prob p) (j : Base) :
    (∑ i, p i * rowK a q i j) = mix a p q j :=
  ResetClock.propagate a q hp j

theorem along (a b : ℝ) (p q v : Vec) (i j : Base)
    (hm : mix (a*b) p v = mix b p q) :
    mix b (rowK a p i) q j = rowK (a*b) v i j :=
  ResetClock.along a b p q v i j hm

theorem centered (a b : ℝ) {p : Vec} (q r : Vec) (hp : Prob p) (i j : Base) :
    joint p (rowK a q) (rowK b r) i j - mix a p q i * mix b p r j =
    a*b*((if i=j then p i else 0) - p i * p j) :=
  ResetClock.centered a b q r hp i j

theorem trace (a b : ℝ) {p : Vec} (q r : Vec) (hp : Prob p) :
    (∑ i, joint p (rowK a q) (rowK b r) i i) - dot (mix a p q) (mix b p r) =
      a*b*(1 - dot p p) :=
  ResetClock.trace a b q r hp

theorem clock {μ t T : ℝ} (rate : 0 < μ) (root : 0 < T) :
    age T (Real.exp (-μ*(T-t))) (Real.exp (-μ*t)) = t :=
  ResetClock.clock rate root

theorem rescale {d e : ℝ} (he : 0 < e) (Q : Matrix Base Base ℝ) :
    e • ((d/e) • Q) = d • Q :=
  ResetClock.rescale he Q

theorem inverse {a : ℝ} {p m : Vec} (ha : a < 1) (hp : Prob p) (hm : Prob m)
    (h : ∀ i, a*p i ≤ m i) :
    Prob (noise a p m) ∧ mix a p (noise a p m) = m :=
  ResetClock.inverse ha hp hm h

theorem feasible {k r : ℝ} {p H R M : Vec} (hk : 0 < k) (hh : k*r < 1)
    (hr : r < 1) (hp : Prob p) (hH : Prob H) (hR : Prob R) (hM : Prob M) :
    Fits (k*r) r p H R M ↔ ∀ i, r*p i ≤ bounds k H R M i :=
  ResetClock.feasible hk hh hr hp hH hR hM

theorem scaled (r : ℝ) {p : Vec} (hp : Prob p) :
    total (fun i => r*p i) = r ∧
    assocMass (fun i => r*p i) = r^2 * (1-dot p p) :=
  ResetClock.scaled r hp

theorem eliminate {k r B : ℝ} {H R M : Vec} (hk : 0 < k) (hh : k*r < 1)
    (pos : 0 < r) (hr : r < 1) (hH : Prob H) (hR : Prob R) (hM : Prob M) :
    (∃ p, Prob p ∧ Fits (k*r) r p H R M ∧ r^2 * (1-dot p p) = B) ↔
    (∃ u : Vec, (∀ i, 0 ≤ u i ∧ u i ≤ bounds k H R M i) ∧
      total u = r ∧ assocMass u = B) :=
  ResetClock.eliminate hk hh pos hr hH hR hM

theorem time_order {T k a b : ℝ} (hT : 0 < T) (hk : 0 < k) (hk' : k < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : age T k b < age T k a :=
  ResetClock.time_order hT hk hk' ha hab hb

theorem smallest {u : Vec} {m t : ℝ} (non : 0 ≤ total u)
    (hm : 0 ≤ m) (ht : m ≤ t) (first : u 0 ≤ m)
    (eq : assocMass (lowerVec m t) ≤ assocMass u) :
    total (lowerVec m t) ≤ total u :=
  ResetClock.smallest non hm ht first eq

theorem loss (u c : Vec) (cap : ∀ i, u i ≤ c i) (least : ∀ i, c 0 ≤ c i) :
    assocMass c - assocMass u ≤ 2*(total c - c 0)*(total c - total u) :=
  ResetClock.loss u c cap least

theorem largest {u c : Vec} {z : ℝ} (cap : ∀ i, u i ≤ c i)
    (least : ∀ i, c 0 ≤ c i) (pos : c 0 < total c)
    (eq : assocMass (upperVec c z) ≥ assocMass u) :
    total u ≤ total (upperVec c z) :=
  ResetClock.largest cap least pos eq

theorem interpolate {c u v : Vec} {r B : ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ c i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c i)
    (tu : total u = r) (tv : total v = r) (lo : assocMass u ≤ B) (hi : B ≤ assocMass v) :
    ∃ w : Vec, (∀ i, 0 ≤ w i ∧ w i ≤ c i) ∧ total w = r ∧ assocMass w = B :=
  ResetClock.interpolate hu hv tu tv lo hi

theorem between {c : Vec} {t z B : ℝ}
    (hc : ∀ i, 0 ≤ c i) (ht : c 0 ≤ t)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec c z) ≤ c 0 + 3*c i)
    (base : total c - c 0 ≤ total (lowerVec (c 0) t))
    (hz : z ≤ c 0) (hL : assocMass (lowerVec (c 0) t) ≥ B)
    (hU : assocMass (upperVec c z) ≤ B) (r : ℝ)
    (left : total (lowerVec (c 0) t) ≤ r) (right : r ≤ total (upperVec c z)) :
    ∃ w : Vec, (∀ i, 0 ≤ w i ∧ w i ≤ c i) ∧ total w = r ∧ assocMass w = B :=
  ResetClock.between hc ht wide base hz hL hU r left right

theorem sharp {k r t z B : ℝ} {H R M c : Vec}
    (hk : 0 < k) (hh : k*r < 1) (pos : 0 < r) (hr : r < 1)
    (hH : Prob H) (hR : Prob R) (hM : Prob M) (eq : c = bounds k H R M)
    (hc : ∀ i, 0 ≤ c i) (ht : c 0 ≤ t)
    (least : ∀ i, c 0 ≤ c i) (rest : c 0 < total c)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec c z) ≤ c 0 + 3*c i)
    (base : total c - c 0 ≤ total (lowerVec (c 0) t))
    (hz : z ≤ c 0) (hL : assocMass (lowerVec (c 0) t) = B)
    (hU : assocMass (upperVec c z) = B) :
    (∃ p, Prob p ∧ Fits (k*r) r p H R M ∧ r^2 * (1-dot p p) = B) ↔
      total (lowerVec (c 0) t) ≤ r ∧ r ≤ total (upperVec c z) :=
  ResetClock.sharp hk hh pos hr hH hR hM eq hc ht least rest wide base hz hL hU

theorem endpoints {c : Vec} {t z B : ℝ}
    (hL : 6 * t * (c 0 + t) = B)
    (hU : 2 * ((c 1+c 2+c 3)*z + c 1*c 2 + c 1*c 3 + c 2*c 3) = B) :
    assocMass (lowerVec (c 0) t) = B ∧ assocMass (upperVec c z) = B :=
  ResetClock.endpoints hL hU

theorem dates {T k a b : ℝ} (hT : 0 < T) (hk : 0 < k) (hk' : k < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    age T k '' Set.Icc a b = Set.Icc (age T k b) (age T k a) :=
  ResetClock.dates hT hk hk' ha hab hb

theorem certify {H R M : Vec} {k B a b d e : ℝ}
    (hk : 0 < k) (hk' : k < 1) (hH : Prob H) (hR : Prob R) (hM : Prob M)
    (x y : Vec) (u v w z : ℝ)
    (small : ∀ i, x i ≤ bounds k H R M i) (large : ∀ i, bounds k H R M i ≤ y i)
    (hx : ∀ i, 0 ≤ x i) (hu : x 0 ≤ u)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec x v) ≤ x 0 + 3*x i)
    (rest : total x - x 0 ≤ total (lowerVec (x 0) u)) (hv : v ≤ x 0)
    (l : B ≤ assocMass (lowerVec (x 0) u)) (h : assocMass (upperVec x v) ≤ B)
    (hy : 0 ≤ y 0) (hw : y 0 ≤ w) (least : ∀ i, y 0 ≤ y i) (other : y 0 < total y)
    (L : assocMass (lowerVec (y 0) w) ≤ B) (U : B ≤ assocMass (upperVec y z))
    (ha : a ≤ total (lowerVec (y 0) w)) (hb : total (lowerVec (x 0) u) ≤ b)
    (hd : d ≤ total (upperVec x v)) (he : total (upperVec y z) ≤ e) :
    encloses k B H R M a b d e :=
  ResetClock.certify hk hk' hH hR hM x y u v w z small large hx hu wide rest hv l h hy hw least other L U ha hb hd he

theorem albInputs :
    moments albH albR albM (483/608) (369/608) (343/608) = (125663/369664, 100097/184832) :=
  ResetClock.albInputs

theorem albBounds {k : ℝ} (hk : 0 < k) (sq : k^2 * (100097/184832) = 125663/369664) :
    encloses k (100097/184832) albH albR albM 0.850106 0.850107 0.855790 0.855791 :=
  ResetClock.albBounds hk sq

theorem afpInputs :
    moments afpH afpR afpM (486/605) (387/605) (365/605) = (27536/73205, 201558/366025) :=
  ResetClock.afpInputs

theorem afpBounds {k : ℝ} (hk : 0 < k) (sq : k^2 * (201558/366025) = 27536/73205) :
    encloses k (201558/366025) afpH afpR afpM 0.856887 0.856888 0.859958 0.859959 :=
  ResetClock.afpBounds hk sq

theorem human_pair {p : Vec} (k r : ℝ) (x y : Vec) (hp : Prob p) :
    (∑ i, joint p (rowK (k*r) x) (fun j => mix r (rowK k p j) y) i i) -
      dot (mix (k*r) p x) (mix r p y) = (k*r)^2 * (1-dot p p) :=
  ResetClock.human_pair k r x y hp

theorem ratio {k r D A B : ℝ} (ha : (k*r)^2*D = A) (hb : r^2*D = B) :
    k^2*B = A :=
  ResetClock.ratio ha hb

theorem stationarity {p : Vec} (a : ℝ) (i : Base) : mix a p p i = p i :=
  ResetClock.stationarity a i

theorem asymmetry (P : Base → Vec) (i : Base)
    (different : (∑ j, P i j) ≠ ∑ j, P j i) : ∃ j, P i j ≠ P j i :=
  ResetClock.asymmetry P i different

theorem badPool {r : ℝ} (hr : 0.850106 ≤ r) (limit : r < 1)
    (h : ℝ) : ¬ Fits h r (average albH albR albM) albH albR albM :=
  ResetClock.badPool hr limit h

theorem bovineTable :
    (∑ i, ∑ j, bovine i j) = 1601 ∧ bowker bovine = 7405793 / 258951 ∧
    (0.463:ℝ)+0.441 = 0.904 ∧ (0.401:ℝ)+0.406 = 0.807 ∧
      (0.807:ℝ) < 0.904 ∧ (0.904:ℝ) < 1.09 :=
  ResetClock.bovineTable

theorem humanTable :
    (∑ i, ∑ j, human i j) = 1601 ∧ bowker human = 38517608802 / 289422749 ∧
    133 ≤ bowker human ∧ bowker human < 133.5 :=
  ResetClock.humanTable

theorem calibrationChange :
    (12.56:ℝ) - 5.0 = 7.56 ∧ (11.5:ℝ) - 5.2 = 6.3 ∧
    (12.56:ℝ) > 2 * 5.0 ∧ (11.5:ℝ) > 2 * 5.2 :=
  ResetClock.calibrationChange

end ResetClockChallenge
