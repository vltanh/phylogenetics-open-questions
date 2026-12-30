module

public import ThreeStateBlocks.ModelDefs
public import ThreeStateBlocks.SourceDefs
public import ThreeStateBlocks.OriginDefs
public import ThreeStateBlocks.ReducedDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ThreeStateBlocksDraft
open ThreeStateBlocks
open Finset
open scoped Classical Matrix BigOperators

theorem forkRows {K : Type*} [Field K]
    (a b w : K) :
    unitRows (fork a b w) ∧
    ∀ i u, (∑ j : Fin 3, if lump j = u then fork a b w i j else 0) =
      binary a b (lump i) u := by
  sorry

theorem forkDet {K : Type*} [Field K]
    (z : Params K) :
    z.P.det = z.alpha * z.beta := by
  sorry

theorem stationaryFork {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b w : K)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1) :
    stochastic (fork a b w) ∧ positiveLaw (start a b w) (fork a b w) ∧
      balanced (start a b w) (fork a b w) := by
  sorry

theorem stationary_and_lumping (a b w : ℚ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1) :
    positiveStationary (stationary a b w) (star a b w) ∧
      (∀ i j, stationary a b w i * star a b w i j =
        stationary a b w j * star a b w j i) ∧
      (∀ i u, (∑ j : Fin 3, if collapse j = u then star a b w i j else 0) =
        baseline a b (collapse i) u) := by
  sorry

theorem projectWord {K : Type*} [Field K]
    (a b w p0 pI : K) (x : Vec K 3) (ys : List Bool) :
    prob x (fork a b w) ![p0,pI,pI] ys =
      prob (grouped x) (binary a b) ![p0,pI] ys := by
  sorry

theorem equalEmissions {K : Type*} [Field K]
    (a b w p0 pI : K) (ys : List Bool) :
    prob (start a b w) (fork a b w) ![p0,pI,pI] ys =
      prob (startTwo a b) (binary a b) ![p0,pI] ys := by
  sorry

theorem collapse_equal_emissions (a b w p0 pI : ℚ)
    (word : List Bool) :
    likelihood (stationary a b w) (star a b w) ![p0,pI,pI] word =
      likelihood (baselineStart a b) (baseline a b) ![p0,pI] word := by
  sorry

theorem increasing :
    StrictMono changeProb ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ changeProb t ∧ changeProb t < 3/4) ∧
    (∀ t, timeOf (changeProb t) = t) := by
  sorry

theorem sourceValidity (s : Source) (hs : s.valid) :
    s.params.active ∧ (∀ i, 0 ≤ s.params.p i ∧ s.params.p i < 3/4) ∧ 0 < s.params.p 0 := by
  sorry

theorem decodeSource (s : Source) (hs : s.valid) :
    decode s.params = s := by
  sorry

theorem realize (z : Params ℝ) (hz : z.active)
    (he : ∀ i, 0 ≤ z.p i ∧ z.p i < 3/4) (hp : 0 < z.p 0) :
    (decode z).valid ∧ (decode z).params = z := by
  sorry

theorem runKernel {n : ℕ}
    (P : Mat ℝ n) (p x : Vec ℝ n) (k : ℕ) (y : Bool) :
    (List.replicate k false ++ [y]).foldl (letterStep P p) x =
      (x ᵥ* runs P p k) ᵥ* Matrix.diagonal (letter p y) := by
  sorry

theorem letterProbability {n : ℕ}
    (pi : Vec ℝ n) (P : Mat ℝ n) (p : Vec ℝ n)
    (hu : unitRows P) (hs : steady pi P) (ys : List Bool) :
    endpoint pi P p ys = wordFactor ys * prob pi P p ys := by
  sorry

theorem nestedSource (a b w p₀ pI : ℝ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hw : 0 < w ∧ w < 1)
    (ys : List Bool) :
    endpoint (start a b w) (fork a b w) ![p₀,pI,pI] ys =
      endpoint (startTwo a b) (binary a b) ![p₀,pI] ys := by
  sorry

theorem priorRatio {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ)
    (pi : ι → Vec ℝ 3) (P : ι → Mat ℝ 3) (p : ι → Vec ℝ 3)
    (rho : κ → Vec ℝ 2) (Q : κ → Mat ℝ 2) (q : κ → Vec ℝ 2)
    (h : ∀ i, unitRows (P i) ∧ steady (pi i) (P i))
    (g : ∀ j, unitRows (Q j) ∧ steady (rho j) (Q j)) (ys : List Bool)
    (hn : priorMean v (fun j => prob (rho j) (Q j) (q j) ys) ≠ 0) :
    priorMean v (fun j => endpoint (rho j) (Q j) (q j) ys) ≠ 0 ∧
    priorMean w (fun i => endpoint (pi i) (P i) (p i) ys) /
      priorMean v (fun j => endpoint (rho j) (Q j) (q j) ys) =
    priorMean w (fun i => prob (pi i) (P i) (p i) ys) /
      priorMean v (fun j => prob (rho j) (Q j) (q j) ys) := by
  sorry

theorem tagStationary {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b q u v : K)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    stochastic (splitP a b q u v) ∧
    (∀ i, 0 ≤ splitStart a b q u v i) ∧ (∑ i, splitStart a b q u v i) = 1 ∧
    steady (splitStart a b q u v) (splitP a b q u v) ∧
    balanced (splitStart a b q u v) (splitP a b q u v) := by
  sorry

theorem mergeTags {K : Type*} [Field K]
    (a b q u v : K) (p : Vec K 3) (x : Vec K 5) (ys : List Bool) :
    prob x (splitP a b q u v) (duplicate p) ys =
      prob (pool x) (fork a b (mixture q u v)) p ys := by
  sorry

theorem tagLikelihood {K : Type*} [Field K]
    (z : Params K) (q u v : K) (hw : mixture q u v = z.w)
    (ys : List Bool) :
    taggedLaw z q u v ys = z.law ys := by
  sorry

theorem calibratedRate {K : Type*} [Field K]
    (q u v w : K) (hu : u ≠ v) :
    mixture q u v = w ↔ q = (w-v)/(u-v) := by
  sorry

theorem anyFraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior)
    (q : K) (hq : 0 ≤ q ∧ q ≤ 1) :
    ∃ u v : K, 0 < v ∧ v < u ∧ u < 1 ∧ mixture q u v = z.w ∧
      ∀ ys, taggedLaw z q u v ys = z.law ys := by
  sorry

theorem calibrationBands {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q w l u j v : K) (hq : 0 ≤ q ∧ q ≤ 1)
    (hl : l ≤ u) (hj : j ≤ v) :
    feasible q w l u j v ↔ mixture q l j ≤ w ∧ w ≤ mixture q u v := by
  sorry

theorem originBounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q w l u j v : K) (hq : 0 ≤ q ∧ q ≤ 1)
    (hl : l ≤ u) (hj : j ≤ v) (h : v < l) :
    feasible q w l u j v ↔ (w-v)/(u-v) ≤ q ∧ q ≤ (w-j)/(l-j) := by
  sorry

theorem posteriorContrast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q u v L H : K)
    (hq : 0 < q ∧ q < 1) (hu : v < u) (hw : 0 < mixture q u v ∧ mixture q u v < 1)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (h : 0 < L+H) :
    q < entryPosterior q u v L H ↔ H < L := by
  sorry

theorem independentMoments {K : Type*} [Field K]
    (P : Mat K 3) (p : Vec K 3) (hp : nonconstant p)
    (hq : nonconstant (P.mulVec p)) (hd : identifyPair p (P.mulVec p)) :
    LinearIndependent K (moments2 P p) := by
  sorry

theorem independentDistinct {K : Type*} [Field K]
    (P : Mat K 3) (p : Vec K 3) (hP : unitRows P)
    (he : P.det ≠ 0) (hp : Function.Injective p) :
    LinearIndependent K (moments2 P p) := by
  sorry

theorem conditional_block_full_rank (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hDet : P.det ≠ 0) (hp : Function.Injective p) :
    LinearIndependent ℚ (twoMomentRows P p) := by
  sorry

theorem independentPairs {K : Type*} [Field K]
    (P : Mat K 3) (p : Vec K 3) (hP : unitRows P)
    (hi : LinearIndependent K (moments2 P p)) (rev : Bool) :
    LinearIndependent K (pairRows P p rev).row := by
  sorry

theorem futurePairs {K : Type*} [Field K]
    (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hd : P.det ≠ 0) (hp : Function.Injective p) :
    (P * pairRows P p false).rank = 3 := by
  sorry

theorem splitBlock {K : Type*} [Field K] {n : ℕ}
    (pi : Vec K n) (P : Mat K n) (p : Vec K n) :
    block pi P p = front pi P p * tail P p := by
  sorry

theorem rankBound {K : Type*} [Field K] {n : ℕ}
    (pi : Vec K n) (P : Mat K n) (p : Vec K n) :
    (block pi P p).rank ≤ n := by
  sorry

theorem reverseKernel {K : Type*} [Field K] {n : ℕ}
    (P : Mat K n) (pi : Vec K n)
    (h : ∀ i, pi i ≠ 0) (hs : steady pi P) :
    unitRows (reverseChain P pi) ∧ (reverseChain P pi).det = P.det := by
  sorry

theorem stationaryBlock {K : Type*} [Field K] {n : ℕ}
    (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (hP : unitRows P) (h : ∀ i, pi i ≠ 0) :
    block pi P p =
      (pairRows (reverseChain P pi) p true)ᵀ * Matrix.diagonal pi * P * pairRows P p false := by
  sorry

theorem rankCriterion {K : Type*} [Field K]
    (pi : Vec K 3) (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hpi : ∀ i, pi i ≠ 0) (hs : steady pi P)
    (hd : P.det ≠ 0) (hp : nonconstant p)
    (hf : identifyPair p (P.mulVec p))
    (hr : identifyPair p ((reverseChain P pi).mulVec p)) :
    (block pi P p).rank = 3 := by
  sorry

theorem rankDistinct {K : Type*} [Field K]
    (pi : Vec K 3) (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hpi : ∀ i, pi i ≠ 0) (hs : steady pi P)
    (hd : P.det ≠ 0) (hp : Function.Injective p) :
    (block pi P p).rank = 3 := by
  sorry

theorem four_symbols_detect_order (pi : Row 3) (P : Kernel 3) (p : Row 3)
    (hP : isStochastic P) (hpi : positiveStationary pi P) (hDet : P.det ≠ 0)
    (hp : Function.Injective p) (hpBounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (smallPi : Row 2) (smallP : Kernel 2) (smallMean : Row 2) :
    (probabilityBlock pi P p).rank = 3 ∧
      (probabilityBlock smallPi smallP smallMean).rank ≤ 2 := by
  sorry

theorem rankFork {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (h : z.separated) :
    (block z.pi z.P z.p).rank = 3 := by
  sorry

theorem observable {K : Type*} [Field K] {n : ℕ} {m : ℕ}
    (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m)
    (hP : unitRows P) (hQ : unitRows Q) (k : ℕ)
    (he : ∀ ys : List Bool, ys.length = k → prob pi P p ys = prob rho Q q ys)
    (xs : List (Option K)) (hl : xs.length ≤ k) :
    observe pi P p xs = observe rho Q q xs := by
  sorry

theorem fromProbes {K : Type*} [Field K] {n : ℕ} {m : ℕ}
    (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m) (u : K)
    (ys : List Bool)
    (he : ∀ bs : List Bool, bs.length = ys.length →
      let xs := bs.map fun b => if b then some u else none
      observe pi P p xs = observe rho Q q xs) :
    prob pi P p ys = prob rho Q q ys := by
  sorry

theorem transitionFrame {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) (x y t : K) :
    z.P.mulVec (z.frame x y t) = z.frame x (z.alpha*y) (z.beta*t) ∧
    (∑ i, z.pi i * z.frame x y t i) = x := by
  sorry

theorem productFrame {K : Type*} [Field K]
    (z : Params K) (x y t : K) :
    (fun i => z.centered i * z.frame x y t i) =
      z.frame (z.r*z.s*z.d*y + z.B*t)
        (z.d*x + z.phi*y - z.v*t) (x - z.r*y + z.psi*t) := by
  sorry

theorem covarianceModes {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) (k : ℕ) :
    z.cov k = z.C k := by
  sorry

theorem two_covariance_modes (z : StarParameter) (hz : z.conditions)
    (k : ℕ) (positive : 1 ≤ k) :
    z.covariance k =
      z.VA * (1-z.a-z.b)^k + z.VB * (1-z.b)^k := by
  sorry

theorem pairedMoment {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) (k : ℕ) :
    z.probes (some z.mu :: (List.replicate k none ++ [some z.mu])) = z.C (k+1) := by
  sorry

theorem tripleMoment {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) (k l : ℕ) :
    z.probes (some z.mu :: (List.replicate k none ++
      some z.mu :: (List.replicate l none ++ [some z.mu]))) = z.T (k+1) (l+1) := by
  sorry

theorem fourthMoment {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) :
    z.probes [some z.mu, some z.mu, some z.mu, some z.mu] = z.quad := by
  sorry

theorem statsFour {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.interior) (hy : y.interior) :
    Same4 z y ↔ ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys := by
  sorry

theorem statsFive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.interior) (hy : y.interior)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    Same5 z y := by
  sorry

theorem singularProjection {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior) (h : z.alpha = 0)
    (u v : K) (hn : u+v ≠ 0) (hu : u*v = z.B) (hv : v-u = z.psi) (ys : List Bool) :
    z.law ys = prob (startTwo (z.b*u/(u+v)) (z.b*v/(u+v)))
      (reducedP z.b u v) ![z.mu-u,z.mu+v] ys := by
  sorry

theorem singularBinary (z : Params ℝ) (hz : z.active) (h : z.alpha = 0)
    (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys := by
  sorry

theorem orderExact (z : Params ℝ) (hz : z.interior)
    (hp : z.p 1 ≤ z.p 2) (he : ∀ i, 0 ≤ z.p i ∧ z.p i ≤ 1) :
    hasBinary z ↔ z.p 1 = z.p 2 ∨ z.alpha = 0 := by
  sorry

theorem singularAlias {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ys : List Bool) :
    prob (start (1/2 : K) (1/2) (2/5)) (fork (1/2) (1/2) (2/5))
      ![1/8,5/16,5/8] ys =
    prob (start (1/2) (1/2) (25/49)) (fork (1/2) (1/2) (25/49))
      ![31/160,9/32,47/80] ys := by
  sorry

theorem reproduceTriple {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.interior)
    (b u v : K) (hn : u+v ≠ 0) (hb : b ≠ 0)
    (h1 : z.C 1 = u*v*(1-b)) (h2 : z.C 2 = u*v*(1-b)^2)
    (h3 : z.T 1 1 = u*v*(1-b)^2*(v-u))
    (ys : List Bool) (len : ys.length = 3) :
    z.law ys = prob (startTwo (b*u/(u+v)) (b*v/(u+v)))
      (reducedP b u v) ![z.mu-u,z.mu+v] ys := by
  sorry

theorem tripleRange {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (hz : z.active)
    (u v : K) (hu : 0 < u) (hv : 0 < v)
    (h2 : 0 < z.C 2) (hw : u*v*z.C 2 = (z.C 1)^2) (ht : (v-u)*z.C 2 = z.T 1 1)
    (l r : K) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    l ≤ z.mu - u ∧ z.mu + v ≤ r := by
  sorry

theorem tripleMimic (z : Params ℝ) (hz : z.active)
    (h2 : 0 < z.C 2) (h1 : z.C 2 < z.C 1) (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, ys.length = 3 →
        z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys := by
  sorry

theorem positiveMimic (z : Params ℝ) (hz : z.active)
    (ha : 0 ≤ z.alpha) (l r : ℝ) (he : ∀ i, l ≤ z.p i ∧ z.p i ≤ r) :
    ∃ a b x y : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ l ≤ x ∧ x < y ∧ y ≤ r ∧
      ∀ ys : List Bool, ys.length = 3 →
        z.law ys = prob (startTwo a b) (binary a b) ![x,y] ys := by
  sorry

theorem three_symbols_sharp (word : List Bool) (len : word.length = 3) :
    likelihood (stationary (1/8) (3/8) (1/2)) (star (1/8) (3/8) (1/2))
      ![1/2,3/8,5/8] word =
    likelihood ![1/2,1/2] (baseline (3/16) (3/16)) ![7/16,9/16] word := by
  sorry

theorem orderedSharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (word : List Bool) (len : word.length = 3) :
    prob (start (1/2 : K) (1/3) (1/3)) (fork (1/2) (1/3) (1/3)) ![1/8,3/8,1/2] word =
    prob ![(3/5 : K),2/5] (binary (2/7) (3/7)) ![5/24,1/2] word := by
  sorry

theorem zeroContrast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : Params K) (h : z.separated) :
    z.C 1 * z.C 3 - (z.C 2)^2 = 0 ↔ z.d = 0 := by
  sorry

theorem identifyModes {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.separated) (hy : y.separated)
    (h : Same5 z y) (hd : z.d ≠ 0) :
    z.alpha = y.alpha ∧ z.beta = y.beta ∧ z.A = y.A ∧ z.B = y.B ∧ z.c = y.c := by
  sorry

theorem identifyBalanced {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.active) (hy : y.active)
    (h : Same4 z y) (hd : z.d = 0) (hd' : y.d = 0) :
    z.alpha = y.alpha ∧ z.beta = y.beta ∧ z.B = y.B ∧ z.c = y.c := by
  sorry

theorem identifyParams {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.active) (hy : y.active)
    (h : Same4 z y) (ha : z.alpha = y.alpha) (hb : z.beta = y.beta)
    (hB : z.B = y.B) (hc : z.c = y.c) : z = y := by
  sorry

theorem balancedFour {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.separated) (hy : y.separated)
    (hd : z.d = 0) (same : ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys) :
    z = y := by
  sorry

theorem fiveIdentify {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.separated) (hy : y.separated)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    z = y := by
  sorry

theorem five_symbols_identify (z other : StarParameter)
    (hz : z.conditions) (ho : other.conditions)
    (anchored : z.mean 0 = other.mean 0 ∨
      (z.mean 0 < z.satelliteMean ↔ other.mean 0 < other.satelliteMean))
    (same : ∀ word, word.length = 5 → z.law word = other.law word) :
    z = other := by
  sorry

theorem fiveOrdered (z y : Params ℝ) (hz : z.separated) (hy : y.interior)
    (hs : y.p 1 ≤ y.p 2) (hb : ∀ i, 0 ≤ y.p i ∧ y.p i ≤ 1)
    (same : ∀ ys : List Bool, ys.length = 5 → z.law ys = y.law ys) :
    z = y := by
  sorry

theorem fiveSharp :
    witnessA.separated ∧ inRange witnessA ∧ 0 < witnessA.alpha ∧
    witnessB.separated ∧ inRange witnessB ∧ 0 < witnessB.alpha ∧ witnessA ≠ witnessB ∧
    (∀ ys : List Bool, ys.length = 4 → witnessA.law ys = witnessB.law ys) ∧
    (∃ ys : List Bool, ys.length = 5 ∧ witnessA.law ys ≠ witnessB.law ys) := by
  sorry

theorem centerIdentity {K : Type*} [Field K]
    (z : Params K) :
    pivot z = -(z.B*z.s*z.beta^2) * ((z.p 0-z.p 1)*(z.p 0-z.p 2)) ∧
    pivot z * z.beta =
      offset z * z.T 1 2 - (offset z)^2 * z.C 3 + z.C 1 * z.C 2 := by
  sorry

theorem knownCenter {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.active) (hi : y.interior)
    (hsort : y.p 1 ≤ y.p 2) (hp : z.p 0 ≠ z.p 1) (hq : z.p 0 ≠ z.p 2) (he : z.p 0 = y.p 0)
    (same : ∀ ys : List Bool, ys.length = 4 → z.law ys = y.law ys) :
    z = y := by
  sorry

theorem knownSharp {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (word : List Bool) (len : word.length = 3) :
    prob (start (1/2 : K) (2/5) (1/2)) (fork (1/2) (2/5) (1/2)) ![1/8,3/8,5/8] word =
    prob (start (1/2 : K) (3/10) (7/9)) (fork (1/2) (3/10) (7/9)) ![1/8,23/56,5/8] word := by
  sorry

theorem branchFive (s t : Source) (hs : s.valid) (ht : t.valid)
    (ha : s.params.alpha ≠ 0)
    (same : ∀ ys : List Bool, ys.length = 5 → s.params.law ys = t.params.law ys) :
    s = t := by
  sorry

theorem branchFour (s t : Source) (hs : s.valid) (ht : t.valid)
    (hl : s.len = t.len) (hp : s.len ≠ s.low) (hq : s.len ≠ s.high)
    (same : ∀ ys : List Bool, ys.length = 4 → s.params.law ys = t.params.law ys) :
    s = t := by
  sorry

theorem calibratedFive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z y : Params K) (hz : z.separated) (hy : y.separated)
    (q r u v : K) (hu : v < u) (hw : mixture q u v = z.w) (hj : mixture r u v = y.w)
    (he : ∀ ys : List Bool, ys.length = 5 → taggedLaw z q u v ys = taggedLaw y r u v ys) :
    z = y ∧ q = r := by
  sorry

theorem sourceOrigins (s t : Source) (hs : s.valid) (ht : t.valid)
    (q r u v : ℝ) (hu : v < u) (hw : mixture q u v = s.w) (hj : mixture r u v = t.w)
    (he : (s.params.alpha ≠ 0 ∧ (∀ ys : List Bool, ys.length = 5 →
              taggedLaw s.params q u v ys = taggedLaw t.params r u v ys)) ∨
          (s.len = t.len ∧ s.len ≠ s.low ∧ s.len ≠ s.high ∧
            (∀ ys : List Bool, ys.length = 4 →
              taggedLaw s.params q u v ys = taggedLaw t.params r u v ys))) :
    s = t ∧ q = r := by
  sorry

end ThreeStateBlocksDraft
