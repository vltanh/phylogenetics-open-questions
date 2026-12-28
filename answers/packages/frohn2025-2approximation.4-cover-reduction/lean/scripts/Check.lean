import CoverTransfer.Solution

set_option autoImplicit false

namespace CoverTransfer

open Finset
open scoped BigOperators Classical

example {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    Covers edges (recover edges selected) := by
  exact CoverTransfer.recover_covers edges selected

example {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    (recover edges selected).card ≤ selected.card + (missed edges selected).card := by
  exact CoverTransfer.recover_card_bound edges selected

example {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score : ℕ)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score) :
    Covers edges (recover edges selected) ∧ 2 * (recover edges selected).card ≤ score := by
  exact CoverTransfer.recover_budget edges selected score charge

example {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected bestCover : Finset V)
    (score : ℕ) (minimum : ∀ cover, Covers edges cover → bestCover.card ≤ cover.card)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (upper : score ≤ 2 * bestCover.card) :
    score = 2 * bestCover.card := by
  exact CoverTransfer.exact_optimum_from_charges edges selected bestCover score minimum charge upper

example {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score tau : ℕ)
    (factor : ℝ) (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (approx : (score : ℝ) ≤ factor * (2 * (tau : ℝ))) :
    Covers edges (recover edges selected) ∧ ((recover edges selected).card : ℝ) ≤ factor * tau := by
  exact CoverTransfer.fixed_factor_transfers edges selected score tau factor charge approx

example (factor : ℝ) (h : factor < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ factor * ((m : ℝ) / 2 + 1) < (m : ℝ) - 1 := by
  exact CoverTransfer.gap_parameter factor h

example (a b : Bool) (xs : List Bool) (h : flips a xs = 0) (m : b ∈ xs) :
    a = b := by
  exact CoverTransfer.along a b xs h m

example (a b : Bool) (xs : List Bool) (h : a ≠ b) :
    1 ≤ path a xs b := by
  exact CoverTransfer.paid a b xs h

example (xs : List Bool) (m : true ∈ xs) :
    2 ≤ path false xs false := by
  exact CoverTransfer.twoEnds xs m

example {V E : Type} [Fintype E] (T : Trace V E) (d : Bool → Bool)
    (e : E) (i : Bool) : path (T.start e i) (T.route e i) (d i) ≤ charge T d := by
  exact CoverTransfer.costAt T d e i

example {V E : Type} (H : E → Finset V) (f : V → Bool)
    (g : E → Bool → V) (h : ∀ e i, g e i ∈ H e) : legal H (constantTrace f g) := by
  exact CoverTransfer.legalConstant H f g h

example {V E : Type} [Fintype E] (f : V → Bool) (g : E → Bool → V)
    (d : Bool → Bool) (h : ∀ e i, f (g e i) = d i) :
    charge (constantTrace f g) d = 0 := by
  exact CoverTransfer.free f g d h

example {V E : Type} [Fintype V] (T : Trace V E) :
    2 * (active T).card ≤ ∑ v, path false (T.word v) false := by
  exact CoverTransfer.privateCost T

example {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (h : legal H T) : 2 * (absent H T).card ≤ charge T (fun _ => true) := by
  exact CoverTransfer.missingCost H T h

example {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (e : E) (b : ∀ v ∈ H e, true ∉ T.word v) : e ∈ absent H T := by
  exact CoverTransfer.noPort H T e b

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (h : legal H T) :
    hits H (patched H T) ∧ 2 * (patched H T).card ≤ coverCost T := by
  exact CoverTransfer.patch H T h

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (D : Finset V) (h : hits H D) :
    ∃ T, legal H T ∧ coverCost T = 2 * D.card := by
  exact CoverTransfer.coverTrace H D h

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (D : Finset V) (hit : hits H D) (least : ∀ d, hits H d → D.card ≤ d.card) :
    IsLeast {s | ∃ T, legal H T ∧ coverCost T = s} (2*D.card) := by
  exact CoverTransfer.minimumTrace H D hit least

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (s t : ℕ) (α : ℝ)
    (h : legal H T) (cost : coverCost T ≤ s) (ratio : (s:ℝ) ≤ α * (2*t)) :
    hits H (patched H T) ∧ ((patched H T).card : ℝ) ≤ α*t := by
  exact CoverTransfer.transfer H T s t α h cost ratio

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (freeLayer : layer T = 0) :
    proper H (fun v => firstState (T.word v)) := by
  exact CoverTransfer.extract H T h freeLayer

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (f : V → Bool) (h : proper H f) :
    ∃ T, legal H T ∧ layer T = 0 := by
  exact CoverTransfer.feasible H f h

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (T : Fin k → Trace V E) (s : ℕ) (h : ∀ i, legal H (T i))
    (cover : 1 + (∑ i, layer (T i)) ≤ s) (bad : ¬∃ f, proper H f) :
    1 + k ≤ s := by
  exact CoverTransfer.repeatGap H k T s h cover bad

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (pos : 0 < k) :
    (∃ T : Fin k → Trace V E, (∀ i, legal H (T i)) ∧
      1 + (∑ i, layer (T i)) < 1 + k) ↔ ∃ f, proper H f := by
  exact CoverTransfer.layerTest H k pos

example {X : Type} [DecidableEq X] (f : X → Bool) (a b : X) :
    (∀ i, ∃ x ∈ ({a,b} : Finset X), f x = i) ↔ f a ≠ f b := by
  exact CoverTransfer.pairTest f a b

example {X : Type} [DecidableEq X] (f : X → Bool) (a b c : X) :
    (∀ i, ∃ x ∈ ({a,b,c} : Finset X), f x = i) ↔ split3 (f a) (f b) (f c) := by
  exact CoverTransfer.tripleTest f a b c

example (a b c : Bool) :
    (∃ t : Bool, split3 a b t ∧ split3 (!t) c false) ↔
      a = true ∨ b = true ∨ c = true := by
  exact CoverTransfer.clause a b c

example {X Y : Type} (H : Y → Finset X) (f : X → Bool)
    (h : proper H f) (z : X) : ∃ g, proper H g ∧ g z = false := by
  exact CoverTransfer.normalize H f h z

example {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : Point V C → Bool)
    (h : proper (tests x y z) f) (a : f none = false) :
    f = colouring (fun v => f (some (.inl v,false))) (fun i => f (some (.inr i,false))) := by
  exact CoverTransfer.polarity x y z f h a

example {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : V → Bool) (g : C → Bool) :
    proper (tests x y z) (colouring f g) ↔
    ∀ i, split3 (value f (x i)) (value f (y i)) (g i) ∧
      split3 (!(g i)) (value f (z i)) false := by
  exact CoverTransfer.testLaw x y z f g

example {V C : Type} [DecidableEq V] [DecidableEq C] (x y z : C → V × Bool) :
    (∃ f, proper (tests x y z) f) ↔ ∃ f, sat x y z f := by
  exact CoverTransfer.encode x y z

example {V E : Type} (H : E → Finset V) (T : Trace V E)
    (h : legal H T) (e : E) :
    conflict H (fun v => firstState (T.word v)) e ≤ toll T e + ∑ v ∈ H e, changes T v := by
  exact CoverTransfer.portTest H T h e

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (w : V → ℕ) (B : ℕ) (cap : ∀ v, incidence H v ≤ B) :
    (∑ e, ∑ v ∈ H e, w v) ≤ B * ∑ v, w v := by
  exact CoverTransfer.degreeBound H w B cap

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) :
    losses H (fun v => firstState (T.word v)) ≤ B * layer T := by
  exact CoverTransfer.chargeErrors H T h B pos cap

example {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (N s : ℕ) (size : N ≤ 24 * Fintype.card E) (cost : 1 + layer T ≤ s) :
    γ * N ≤ 24 * (B:ℝ) * (s-1) := by
  exact CoverTransfer.linearGap H T h B pos cap γ positive far N s size cost

example {V E : Type} (H : E → Finset V) (occ : V → List (E × Bool))
    (f : V → E → Bool → Bool) (g : E → Bool → V) (r : E → Bool → List Bool)
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (member : ∀ e i, g e i ∈ H e) :
    legal H (orderedTrace occ f g r) := by
  exact CoverTransfer.validOrder H occ f g r listed member

example {V E : Type} (H : E → Finset V) (f : V → E → Bool → Bool)
    (e : E) (i : Bool) (nonempty : (H e).Nonempty) :
    (∃ v ∈ H e, path (f v e i) [] i = missCost H f e i) ∧
      ∀ v ∈ H e, ∀ r, missCost H f e i ≤ path (f v e i) r i := by
  exact CoverTransfer.optimizeRoute H f e i nonempty

example {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool)) (f : V → E → Bool → Bool)
    (nonempty : ∀ e, (H e).Nonempty) :
    IsLeast {s | ∃ g r, (∀ e i, g e i ∈ H e) ∧ layer (orderedTrace occ f g r) = s}
      (energy H occ f) := by
  exact CoverTransfer.exactEnergy H occ f nonempty

example {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) :
    (∃ f, energy H occ f = 0) ↔ ∃ g, proper H g := by
  exact CoverTransfer.energyZero H occ listed nonempty

example {V C : Type} [DecidableEq V] [DecidableEq C]
    [Fintype (Point V C)] [Fintype (Test V C)] (x y z : C → V × Bool)
    (occ : Point V C → List (Test V C × Bool))
    (listed : ∀ e i v, v ∈ tests x y z e → (e,i) ∈ occ v) :
    (∃ f, 1 + energy (tests x y z) occ f = 1) ↔ ∃ g, sat x y z g := by
  exact CoverTransfer.decision x y z occ listed

example {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (small : Fintype.card V ≤ 3*Fintype.card E)
    (f : V → E → Bool → Bool) :
    γ * (6 * ((Fintype.card V : ℝ) + Fintype.card E)) ≤
      24 * B * (energy H occ f : ℝ) := by
  exact CoverTransfer.boundedLoss H occ listed nonempty B pos cap γ positive far small f

example {X Y : Type} (u : X → ℕ) (v : Y → ℕ) (project : Y → X)
    (a : X) (b : Y) (extra : ℕ)
    (lower : ∀ x, u a ≤ u x)
    (upper : ∃ y, v y ≤ u a + extra)
    (back : ∀ y, u (project y) + extra ≤ v y)
    (best : ∀ y, v b ≤ v y) :
    v b = u a + extra ∧
    ∀ y, v y ≤ 2*v b → u (project y) ≤ 2*u a + extra := by
  exact CoverTransfer.augmented u v project a b extra lower upper back best

example {X Y L : Type} (u : X → ℕ) (v : L → Y → ℕ)
    (project : Y → X) (guess : X → L) (alg : L → Y)
    (a best : X) (lift : ∀ x, ∃ y, v (guess x) y ≤ u x)
    (back : ∀ l y, u (project y) ≤ v l y)
    (guarantee : ∀ l y, v l (alg l) ≤ 2*v l y)
    (chosen : ∀ l, u best ≤ u (project (alg l))) :
    u best ≤ 2*u a := by
  exact CoverTransfer.labelled u v project guess alg a best lift back guarantee chosen

example (s best n b : ℕ) (upper : s ≤ 2*(best+b)) (back : n ≤ s) :
    n ≤ 2*best + 2*b := by
  exact CoverTransfer.oneRun s best n b upper back

example {S : Type} (on : Bool) (x z y : S) :
    retainedArc on x y ≤ subdivide on x z y ∧
      subdivide on x x y = retainedArc on x y := by
  exact CoverTransfer.suppressArc on x z y

example {I S : Type} [Fintype I] (base : ℕ) (on : I → Bool)
    (x y z a : I → S) :
    originalScore base on x y ≤ repairScore base on x y z a ∧
      repairScore base on x y x x = originalScore base on x y ∧
      repairScore base on x y x a ≤ originalScore base on x y + Fintype.card I := by
  exact CoverTransfer.repairFees base on x y z a

example {S : Type} (T : Pendant S) (s : S) :
    (insert s (tips T).toFinset).card ≤ edit s (topState T) + pendantCost T + 1 := by
  exact CoverTransfer.colourBudget T s

example {S : Type} [Fintype S] (T : Pendant S) (s : S) (h : exactTips T) :
    Fintype.card S - 1 ≤ edit s (topState T) + pendantCost T ∧
    exactTips (repaint s T) ∧ edit s (topState (repaint s T)) + pendantCost (repaint s T) =
      Fintype.card S - 1 := by
  exact CoverTransfer.paletteCharge T s h

example {I S : Type} [Fintype I] [Fintype S] (base : ℕ) (on : I → Bool)
    (x y z : I → S) (T : I → Pendant S) (tipsAll : ∀ i, exactTips (T i)) :
    originalScore base on x y + Fintype.card I * (Fintype.card S - 1) ≤
      bundleCost base on x y z T ∧
    bundleCost base on x y x (fun i => repaint (x i) (T i)) =
      originalScore base on x y + Fintype.card I * (Fintype.card S - 1) := by
  exact CoverTransfer.bundleIdentity base on x y z T tipsAll

example {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (d : Request E)
    (valid : enabled own d) (b i : Bool)
    (stable : transitions order P (terminal d b) = 0) :
    firstBit order P (terminal d b) = P.port (terminal d b) d i := by
  exact CoverTransfer.fixedWord own order listed P d valid b i stable

example {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (d : Request E)
    (valid : enabled own d) (zero : pairFee P d = 0)
    (l : transitions order P (terminal d false) = 0)
    (r : transitions order P (terminal d true) = 0) :
    firstBit order P (terminal d false) ≠ firstBit order P (terminal d true) := by
  exact CoverTransfer.splitRequest own order listed P d valid zero l r

example {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) (i : Inc E)
    (good : transitions order P (i,false) + transitions order P (i,true) +
      checkFee own P i = 0) :
    transitions order P (i,false) = 0 ∧
      firstBit order P (i,false) = decode own order P (own i) := by
  exact CoverTransfer.paidMismatch own order listed P i good

example {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (P : Pass E) :
    uncut own (decode own order P) ≤ passCost own order P := by
  exact CoverTransfer.passDecoding own order listed P

example {V E : Type} (own : Inc E → V) (c : V → Bool)
    (d : Request E) :
    pairFee (staticPass own c) d =
      if staticBit own c (terminal d false) = staticBit own c (terminal d true)
      then 1 else 0 := by
  exact CoverTransfer.chargeStatic own c d

example {V E : Type} [Fintype E] (own : Inc E → V) (c : V → Bool) :
    passRoutes own (staticPass own c) = uncut own c := by
  exact CoverTransfer.staticRoutes own c

example {E : Type} [Fintype E] (front back : Guard E) :
    4 * Fintype.card E ≤ (∑ w, (move false (front.port w) + move (back.port w) false)) +
      ∑ i, (guardRoute front i + guardRoute back i) := by
  exact CoverTransfer.twoGuards front back

example {E : Type} (order : OrderAt E) (w : Rail E)
    (front back : Guard E) (passes : List (Pass E)) (q : Bool) :
    (move false (front.port w) + move (back.port w) false) +
      (passes.map fun P => transitions order P w).sum ≤
    path false (q :: wire order front back passes w) false := by
  exact CoverTransfer.wireLow order w front back passes q

example {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) :
    4 * Fintype.card E + (passes.map (passCost own order)).sum ≤
      networkScore own order B lab front back passes := by
  exact CoverTransfer.guardAccount own order B lab front back passes

example {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (c : V → Bool) (t : ℕ) (w : Rail E) :
    path false (false :: wire order (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) w) false =
      if staticBit own c w then 2 else 0 := by
  exact CoverTransfer.constantWire own order c t w

example {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (c : V → Bool) (t : ℕ) :
    networkScore own order B (fun _ => false) (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) = 4 * Fintype.card E + t * uncut own c := by
  exact CoverTransfer.staticScore own order B c t

example {V E : Type} [Fintype E] (own : Inc E → V) :
    listedPair own (railOrder own) ∧
    (requests own).Nodup ∧
    (∀ d : Request E, terminal d false ≠ terminal d true) ∧
    ∀ w, (railOrder own w).Nodup ∧
      ∀ d i, (d,i) ∈ railOrder own w ↔ enabled own d ∧ ∃ b, terminal d b = w := by
  exact CoverTransfer.railSchedule own

example {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) (pos : 0 < passes.length) :
    ∃ P ∈ passes, 4 * Fintype.card E + passes.length * uncut own (decode own order P) ≤
      networkScore own order B lab front back passes := by
  exact CoverTransfer.decodeBest own order listed B lab front back passes pos

example {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (listed : listedPair own order) (B : Scaffold R E) (t : ℕ)
    (c : V → Bool) (least : ∀ x, uncut own c ≤ uncut own x) :
    IsLeast (netScores own order B t) (4 * Fintype.card E + t * uncut own c) := by
  exact CoverTransfer.uncutIdentity own order listed B t c least

example {V E R : Type} [Fintype E] (own : Inc E → V) (B : Scaffold R E)
    (k K t : ℕ) (positive : 1 ≤ k) (large : 4 * Fintype.card E ≤ t) (nonzero : 0 < t) :
    ((∃ c, uncut own c ≤ k) →
      ∃ s ∈ netScores own (railOrder own) B t, s ≤ 2 * t * k) ∧
    ((∀ c, K * k < uncut own c) →
      ∀ s ∈ netScores own (railOrder own) B t, K * t * k < s) := by
  exact CoverTransfer.uncutGap own B k K t positive large nonzero

example {V E : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (P : Pass E) :
    violations own want (decode own order P) ≤ clausePass own want order P := by
  exact CoverTransfer.clauseDecoding own want order listed P

example {V E : Type} [Fintype E] (own : Inc E → V)
    (want : E → Bool) (c : V → Bool) :
    clauseRoutes own want (staticPass own c) = violations own want c := by
  exact CoverTransfer.staticClauseRoutes own want c

example {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (B : Scaffold R E) (c : V → Bool) (t : ℕ) :
    clauseScore own want order B (fun _ => false) (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) = 4 * Fintype.card E + t * violations own want c := by
  exact CoverTransfer.clauseUpper own want order B c t

example {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (lab : R ⊕ Rail E → Bool) (front back : Guard E) (passes : List (Pass E))
    (c : ℕ) (h : ∀ P ∈ passes, c ≤ violations own want (decode own order P)) :
    4 * Fintype.card E + passes.length * c ≤
      clauseScore own want order B lab front back passes := by
  exact CoverTransfer.clauseLower own want order listed B lab front back passes c h

example {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (c : V → Bool) (least : ∀ x, violations own want c ≤ violations own want x)
    (t : ℕ) :
    IsLeast (clauseScores own want order B t) (4 * Fintype.card E + t * violations own want c) := by
  exact CoverTransfer.clauseIdentity own want order listed B c least t

example {V E R : Type} [Fintype E] (own : Inc E → V) (want : E → Bool)
    (order : OrderAt E) (listed : listedPair own order) (B : Scaffold R E)
    (lab : R ⊕ Rail E → Bool) (front back : Guard E) (passes : List (Pass E))
    (nonempty : 0 < passes.length) :
    ∃ P ∈ passes, 4 * Fintype.card E + passes.length * violations own want (decode own order P)
      ≤ clauseScore own want order B lab front back passes := by
  exact CoverTransfer.recoverAssignment own want order listed B lab front back passes nonempty

example (α β : ℝ) (lo : 1 ≤ α) (gap : α < β) :
    ∃ h : ℕ, 0 < h ∧ ∀ m t u v s : ℕ, 0 < t → 0 < u → 4*m*h ≤ t →
    4*m + t*v ≤ s → (s : ℝ) ≤ α * (4*m + t*u) → (v : ℝ) ≤ β*u := by
  exact CoverTransfer.repetitionFactor α β lo gap

example {S : Type} [Fintype S] (δ : ℝ) (β γ : S → ℝ)
    (assigned : δ = 1) (u : ∀ i, β i = 0) (v : ∀ i, γ i = 0) : ¬dual36 δ β γ := by
  exact CoverTransfer.omittedDual δ β γ assigned u v

example (x : ℝ) (unit : x = 0 ∨ x = 1) :
    lpIncoming (1/2) x (1/2) 0 ∧ lpOrdinary x (1/2) (1/2) ∧
    lpOrdinary (1/2) x (1/2) ∧ lpOrdinary x x 0 ∧ lpOrdinary (1/2) (1/2) 0 := by
  exact CoverTransfer.halfRows x unit

example {R : Type} (B : Scaffold R Unit) (t : ℕ) :
    IsLeast (netScores (fun _ : Inc Unit => ()) (railOrder (fun _ => ())) B t) (4+t) := by
  exact CoverTransfer.relaxationGap B t

example (k : ℕ) :
    Replay (events (List.replicate k allLeft)) {false} ∧
    leftChoices (List.replicate k allLeft) := by
  exact CoverTransfer.replayLeft k

example (root : Bool) (gate : Bool → Bool) (Z : List Zig)
    (same : leftChoices Z) : Z.length ≤ zigScore root gate Z := by
  exact CoverTransfer.anyLeftLabelling root gate Z same

example (k : ℕ) (positive : 0 < k) :
    zigScore false (fun _ => false) (List.replicate k opposite) = 2 ∧
    zigScore false (fun _ => false) (List.replicate k allLeft) = k := by
  exact CoverTransfer.explicitZig k positive

example (k : ℕ) (large : 2 ≤ k) : IsLeast (zigScores k) 2 := by
  exact CoverTransfer.zigMinimum k large

example (k : ℕ) (large : 2 ≤ k) :
    IsLeast (zigScores k) 2 ∧
    IsLeast {s | ∃ root gate Z, List.length Z = k ∧ Replay (events Z) {false} ∧
      zigScore root gate Z = s} k := by
  exact CoverTransfer.alternatingRatio k large

example {S : Type} [Fintype S] [Nonempty S] [LinearOrder S]
    (p : S → ℝ) (hp : distribution p) : ∃ q, truncated p q := by
  exact CoverTransfer.truncateExists p hp

example {S : Type} [Fintype S] [LinearOrder S] (p q : S → ℝ)
    (h : truncated p q) (A : Finset S) (pre : initialSet A) :
    min 1 (2 * weight p A) ≤ weight q A := by
  exact CoverTransfer.prefixMass p q h A pre

example {S : Type} [Fintype S] [LinearOrder S] (p q a b : S → ℝ)
    (hp : distribution p) (hq : distribution q)
    (ha : truncated p a) (hb : truncated q b) : tv a b ≤ 2 * tv p q := by
  exact CoverTransfer.doubleVariation p q a b hp hq ha hb

example {S : Type} [Fintype S] [Nonempty S] (p q u : S → ℝ)
    (hp : distribution p) (hq : distribution q) :
    ∃ m : S → ℝ, (∀ s, IsLeast {r | ∃ t, u t + change s t = r} (m s)) ∧
      avg p m ≤ avg q u + tv p q := by
  exact CoverTransfer.leafMessage p q u hp hq

example {V E S : Type} [Fintype V] [Fintype S] [Nonempty S]
    (F : Forest V E) (A : Finset E) (u p : V → S → ℝ) (law : ∀ v, distribution (p v)) :
    ∃ x, treeCost F A u x ≤ treeLP F A u p := by
  exact CoverTransfer.forestLabelling F A u p law

example {V S : Type} [Fintype S] [LinearOrder S] (d : Demand V S)
    (p q : V → S → ℝ) (h : ∀ v, truncated (p v) (q v))
    (a : initialSet d.wanted) :
    avg (q (side d p)) (fine d.wanted) ≤ due d p := by
  exact CoverTransfer.orientDemand d p q h a

example {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [LinearOrder S] (F : Forest V E) (D : J → Demand V S)
    (u p q : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (D j).wanted)
    (law : ∀ v, distribution (p v)) (trunc : ∀ v, truncated (p v) (q v)) :
    treeLP F univ (assigned D p u) q ≤ 2 * spsLP F D u p := by
  exact CoverTransfer.orientForest F D u p q nonneg nested law trunc

example {V E J S : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype S]
    (F : Forest V E) (D : J → Demand V S) (u : V → S → ℝ) (x : V → S) :
    spsLP F D u (fun v => pointMass (x v)) = spsCost F D u x := by
  exact CoverTransfer.integralCost F D u x

example {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [Nonempty S] [LinearOrder S] (F : Forest V E) (D : J → Demand V S)
    (u p : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (D j).wanted) (law : ∀ v, distribution (p v))
    (optimal : ∀ q, (∀ v, distribution (q v)) → spsLP F D u p ≤ spsLP F D u q) :
    ∃ x, ∀ y, treeCost F univ (assigned D p u) x ≤ 2 * spsCost F D u y := by
  exact CoverTransfer.nestedDouble F D u p nonneg nested law optimal

example {V S : Type} [Fintype S] (d : Twig V S) (a : S) :
    IsLeast {x | ∃ b, twigFee d a b = x}
      ((d.base:ℝ) + fine (preferred d).wanted a) := by
  exact CoverTransfer.rootTable d a

example {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    (F : Forest V E) (D : J → Demand V S) (u p : V → S → ℝ) (x : V → S) :
    switchTree F D u x (fun j => decide
      (weight (p (D j).left) (D j).wanted ≤ weight (p (D j).right) (D j).wanted)) =
    treeCost F univ (assigned D p u) x := by
  exact CoverTransfer.fixedTreeCost F D u p x

example {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [Nonempty S] [LinearOrder S] (F : Forest V E) (D : J → Twig V S)
    (u p : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (preferred (D j)).wanted) (law : ∀ v, distribution (p v))
    (optimal : ∀ q, (∀ v, distribution (q v)) →
      spsLP F (fun j => preferred (D j)) u p ≤ spsLP F (fun j => preferred (D j)) u q) :
    ∃ x choose z, ∀ y r w,
      twigTotal F D u x choose z + (∑ j, ((D j).base:ℝ)) ≤ 2 * twigTotal F D u y r w := by
  exact CoverTransfer.twigRatio F D u p nonneg nested law optimal

example {V : Type} (p : V → Option V) (a b c : V)
    (ha : p a = none) (hb : p b = none) (A B : Finset V)
    (x : Route p a c A) (y : Route p b c B) : a = b := by
  exact CoverTransfer.sameSource p a b c ha hb A B x y

example {V R S : Type} [Fintype R] (N : DAG V R S) (A : Tracks N) :
    (↑(univ : Finset R) : Set R).PairwiseDisjoint A.edges := by
  exact CoverTransfer.disjointTracks N A

example {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (f : V → ℕ) :
    (∑ v, f v) = (∑ v ∈ extraArcs A, f v) + ∑ r, ∑ v ∈ A.edges r, f v := by
  exact CoverTransfer.splitArcs N A f

example {V R S : Type} (N : DAG V R S) (x : V → S)
    (a b : V) (A : Finset V) (p : Route N.ordinary a b A)
    (h : (∑ v ∈ A, edgeDiff N x v) = 0) : x a = x b := by
  exact CoverTransfer.pathLoss N x a b A p h

example {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (h : matchesTips N x) :
    (exceptional A x).card ≤ (unanchored A).card + (∑ v, edgeDiff N x v) := by
  exact CoverTransfer.exceptionalBound N A x h

example {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S) (x : V → S) :
    IsLeast {s | ∃ b, switchCost N x b = s} (objective N x) := by
  exact CoverTransfer.chooseSwitch N x

example {V R S : Type} [Fintype V] [Nonempty S] (N : DAG V R S)
    (tag : R → Tag) (p : V → Option S) : ∃ x, completion N tag p x := by
  exact CoverTransfer.completeIndicators N tag p

example {S : Type} [Fintype S] (a : Option S) (s : S) :
    backward a (some s) = 1 - flag a s ∧
      backward a none = 0 ∧
      ∀ d, support (some s) a d = if s = d then 0 else 1 - flag a s := by
  exact CoverTransfer.arrowSum a s

example {S : Type} [Fintype S] (a b : Option S) (d : S) :
    directed a b d + flag b d = backward a b + flag a d := by
  exact CoverTransfer.reverseImplication a b d

example {V R S : Type} [Fintype S] (N : DAG V R S) (A : Tracks N)
    (tag : R → Tag) (p : V → Option S) (tips : fixedIndicators N p) (r : R) :
    (∑ v ∈ A.edges r, edgeClauses N p v (reversal A tag r)) + rebate A tag p r =
      (∑ v ∈ A.edges r, edgeClauses N p v none) := by
  exact CoverTransfer.trackRebate N A tag p tips r

example {S : Type} [Fintype S] (a b : S) :
    backward (some a) (some b) = edit a b := by
  exact CoverTransfer.backwardFull a b

example {V R S : Type} [Fintype S] (N : DAG V R S)
    (tag : R → Tag) (p : V → Option S) (x : V → S) (fills : completion N tag p x)
    (v : V) : edgeDiff N x v ≤ edgeClauses N p v none := by
  exact CoverTransfer.edgeBound N tag p x fills v

example {V R S : Type} [Fintype S] (N : DAG V R S)
    (x : V → S) (v : V) : edgeClauses N (full x) v none = edgeDiff N x v := by
  exact CoverTransfer.edgeFull N x v

example {V R S : Type} [Fintype S] (N : DAG V R S)
    (A : Tracks N) (tag : R → Tag) (p : V → Option S) (x : V → S)
    (fills : completion N tag p x) (ok : compatible A tag p) (r : R) :
    reticDiff N x r + rebate A tag p r ≤ reticClauses A tag p r := by
  exact CoverTransfer.taggedReticBound N A tag p x fills ok r

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (A : Tracks N) (tag : R → Tag) (p : V → Option S)
    (tips : fixedIndicators N p) (ok : compatible A tag p) :
    ∃ x, matchesTips N x ∧ objective N x ≤ soft A tag p := by
  exact CoverTransfer.softDecodes N A tag p tips ok

example {V R S : Type} (N : DAG V R S) (A : Tracks N)
    (x : V → S) (r : R) :
    edit (x (N.parent r (goodTag A x r).1)) (x (N.head r)) = reticDiff N x r := by
  exact CoverTransfer.parentFit N A x r

example {S : Type} (a b s : S) :
    baseClause (some a) (some b) s = among a b s := by
  exact CoverTransfer.fullBase a b s

example {V R S : Type} [Fintype R] (N : DAG V R S) (A : Tracks N)
    (x : V → S) (tag : R → Tag)
    (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) :
    compatible A tag (full x) := by
  exact CoverTransfer.tagFeasible N A x tag h

example {V R S : Type} [Fintype S] [Fintype R] (N : DAG V R S)
    (A : Tracks N) (x : V → S) (tag : R → Tag)
    (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) (r : R) :
    reticClauses A tag (full x) r = reticDiff N x r + rebate A tag (full x) r := by
  exact CoverTransfer.exactTagFee N A x tag h r

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x)
    (tag : R → Tag) (h : ∀ r ∈ exceptional A x, tag r = goodTag A x r) :
    fixedIndicators N (full x) ∧ compatible A tag (full x) ∧
      soft A tag (full x) = objective N x := by
  exact CoverTransfer.softEncodes N A x tips tag h

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (A : Tracks N) (k : ℕ) (T : Finset (R → Tag))
    (univTags : universalTags T (k + (unanchored A).card)) :
    (∃ x b, matchesTips N x ∧ switchCost N x b ≤ k) ↔
    ∃ tag ∈ T, ∃ p, fixedIndicators N p ∧ compatible A tag p ∧ soft A tag p ≤ k := by
  exact CoverTransfer.budgetReduction N A k T univTags

example {V S : Type} (X : V → S → Bool) :
    partialFlags X ↔ ∃ p : V → Option S, ∀ v i, X v i = true ↔ p v = some i := by
  exact CoverTransfer.flagsIff X

example {S : Type} (a b : Option S) (s : S) :
    implication a b s = twoClause (!(decide (a = some s))) (decide (b = some s)) ∧
    baseClause a b s = twoClause (decide (a = some s)) (decide (b = some s)) := by
  exact CoverTransfer.clauseRows a b s

example (a b : Bool) :
    IsLeast {k | ∃ c, twoClause a c + twoClause (!c) b = k} (twoClause a b) := by
  exact CoverTransfer.splitClause a b

example {V R S : Type} [Fintype V] [Fintype R] (N : DAG V R S) :
    ∃ A : Tracks N, unanchored A = noTaxon N ∧
      (unanchored A).card ≤ (univ.filter (dead N)).card := by
  exact CoverTransfer.optimalTracks N

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S] [Nonempty S]
    (N : DAG V R S) (k : ℕ) (T : Finset (R → Tag))
    (family : universalTags T (k + (univ.filter (dead N)).card)) :
    ∃ A : Tracks N, unanchored A = noTaxon N ∧
      ((∃ x b, matchesTips N x ∧ switchCost N x b ≤ k) ↔
        ∃ tag ∈ T, ∃ p, fixedIndicators N p ∧ compatible A tag p ∧ soft A tag p ≤ k) := by
  exact CoverTransfer.omnianBudget N k T family

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x)
    (guess : R → Bool) (agree : ∀ r, anchor A r = none → guess r = (goodTag A x r).1) :
    soft A (oneSide A guess false) (full x) + soft A (oneSide A guess true) (full x) ≤
      5 * objective N x := by
  exact CoverTransfer.averageTags N A x tips guess agree

example {V R S : Type} [Fintype V] [Fintype R] [Fintype S]
    (N : DAG V R S) (A : Tracks N) (x : V → S) (tips : matchesTips N x) :
    ∃ g b, compatible A (oneSide A g b) (full x) ∧
      2 * soft A (oneSide A g b) (full x) ≤ 5 * objective N x := by
  exact CoverTransfer.approximateTags N A x tips

example {S : Type} (T : Clade S) (a b : S)
    (j : ℕ) (feasible : Descend T a b j) : (observed T \ {a,b}).card ≤ j := by
  exact CoverTransfer.introduced T a b j feasible

example {S : Type} (T : Clade S) (a b : S) (h : observed T ⊆ {a,b}) :
    Descend T a b 0 := by
  exact CoverTransfer.inheritSet T a b h

example {S : Type} (T : Clade S) (a b : S) :
    IsLeast (parentalCosts T a b) (price T a b) := by
  exact CoverTransfer.bestPrice T a b

example {S : Type} (T : Clade S) (a b : S) :
    (observed T \ {a,b}).card ≤ price T a b := by
  exact CoverTransfer.priceLower T a b

example {S : Type} (T : Clade S) (a b x y : S) :
    price T x y ≤ price T a b + 2 := by
  exact CoverTransfer.newParents T a b x y

example {S : Type} (T : Clade S) (a b : S) (small : (observed T).card ≤ 2) :
    price T a b = (observed T \ {a,b}).card := by
  exact CoverTransfer.twoStatePrice T a b small

example {S : Type} (T : Clade S) (f g : S → S)
    (preserve : ∀ s ∈ observed T, f s = s ∧ g s = s) (a b : S)
    (n : ℕ) (h : Descend T a b n) : ∃ k ≤ n, Descend T (f a) (g b) k := by
  exact CoverTransfer.colourMap T f g preserve a b n h

example {S : Type} (T : Clade S) (a b x y : S)
    (l : a ∈ observed T → x = a) (r : b ∈ observed T → y = b) :
    price T x y ≤ price T a b := by
  exact CoverTransfer.parentSupport T a b x y l r

example {S : Type} (a b d : S) :
    price (.tip d) a b = among a b d := by
  exact CoverTransfer.directLeaf a b d

example {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x : V → S)
    (d : J → S) (terminal : ∀ j, G.tree j = .tip (d j)) :
    IsLeast {s | ∃ pick r, simpleScore G x pick r d = s} (parental G x) := by
  exact CoverTransfer.parentalSwitch G x d terminal

example {S : Type} (T : Clade S) (a b : S) :
    smallBill T (some a) (some b) =
    if (observed T).card ≤ 2 then price T a b else 0 := by
  exact CoverTransfer.fullLight T a b

example {V J S : Type} [Fintype V] [Fintype J] [Fintype S] [Nonempty S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (p : V → Option S) (fixed : fixedIndicators N p) :
    ∃ x, matchesTips N x ∧ (∀ v s, p v = some s → x v = s) ∧
        lightScore G x ≤ lightFormula N G p := by
  exact CoverTransfer.simplifyPartial N G upper p fixed

example {V J S : Type} [Fintype V] [Fintype J] [Fintype S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (x : V → S) : lightFormula N G (full x) = lightScore G x := by
  exact CoverTransfer.simplifyFull N G upper x

example {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x : V → S) :
    lightScore G x + (complexTrees G).card ≤ parental G x := by
  exact CoverTransfer.limitComplex G x

example {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S)
    (fixed : sameParents G x y) : parental G x + lightScore G y = parental G y + lightScore G x := by
  exact CoverTransfer.keepParents G x y fixed

example {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S) :
    parental G y + lightScore G x ≤ parental G x + lightScore G y + 2 * (complexTrees G).card := by
  exact CoverTransfer.compareParents G x y

example {V J S : Type} [Fintype J] (G : LowerTrees V J S) (x y : V → S)
    (C : ℝ) (base : 3 ≤ C) (algorithm : (lightScore G y : ℝ) ≤ C * lightScore G x) :
    (parental G y : ℝ) ≤ C * parental G x := by
  exact CoverTransfer.parentalRatio G x y C base algorithm

example {V J S : Type} [Fintype J] (G : LowerTrees V J S)
    (x : V → S) : menuWeight G ≤ 16 ^ parental G x := by
  exact CoverTransfer.menuBound G x

example {V J S : Type} [Fintype J] (G : LowerTrees V J S)
    (x y : V → S) (compatible : preserveLarge G x y)
    (low : lightScore G y ≤ lightScore G x) : parental G y ≤ parental G x := by
  exact CoverTransfer.parentalProjection G x y compatible low

example {V J S : Type} [Fintype V] [Fintype J] [Fintype S] [Nonempty S]
    (N : DAG V Empty S) (G : LowerTrees V J S) (upper : ordinaryUpper N G)
    (x : V → S) (k : ℕ) (h : parental G x ≤ k) :
    menuWeight G ≤ 16 ^ k ∧ lightFormula N G (full x) ≤ k ∧
      ∀ p, fixedIndicators N p →
        (∀ j ∈ complexTrees G, ∀ v ∈ ({G.first j,G.second j} : Finset V),
          x v ∈ observed (G.tree j) → p v = some (x v)) →
        lightFormula N G p ≤ lightFormula N G (full x) →
        ∃ y, matchesTips N y ∧ parental G y ≤ k := by
  exact CoverTransfer.parentalBranch N G upper x k h

example (W m a b t : ℕ) (positive : 1 ≤ W) (diff : a + t ≤ b) (bound : b ≤ m) :
    W ^ t * W ^ (m - b) ≤ W ^ (m - a) := by
  exact CoverTransfer.jointRatio W m a b t positive diff bound

example {A : Type} [Fintype A] (W m : ℕ) (positive : 1 ≤ W)
    (cost : A → ℕ) (a : A) (least : ∀ b, cost a ≤ cost b) :
    W ^ (m - cost a) ≤ evidenceWeight W m cost ∧
      evidenceWeight W m cost ≤ Fintype.card A * W ^ (m - cost a) := by
  exact CoverTransfer.summedLikelihood W m positive cost a least

example {A B : Type} [Fintype A] [Fintype B]
    (W m C : ℕ) (large : C * Fintype.card B < W)
    (x : A → ℕ) (y : B → ℕ) (a : A) (b : B)
    (bestX : ∀ i, x a ≤ x i) (bestY : ∀ i, y b ≤ y i) (bound : y b ≤ m)
    (lower : x a < y b) :
    C * evidenceWeight W m y < evidenceWeight W m x := by
  exact CoverTransfer.likelihoodGap W m C large x y a b bestX bestY bound lower

end CoverTransfer
