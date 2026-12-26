module

public import CoverTransfer.Formula
public import CoverTransfer.Schedule

public section

namespace CoverTransfer
open Finset
open scoped Classical

theorem recover_covers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    Covers edges (recover edges selected) := by
  sorry

theorem recover_card_bound {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) :
    (recover edges selected).card ≤ selected.card + (missed edges selected).card := by
  sorry

theorem recover_budget {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score : ℕ)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score) :
    Covers edges (recover edges selected) ∧ 2 * (recover edges selected).card ≤ score := by
  sorry

theorem exact_optimum_from_charges {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected bestCover : Finset V)
    (score : ℕ) (minimum : ∀ cover, Covers edges cover → bestCover.card ≤ cover.card)
    (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (upper : score ≤ 2 * bestCover.card) :
    score = 2 * bestCover.card := by
  sorry

theorem fixed_factor_transfers {V : Type} [DecidableEq V] (edges : Finset (V × V)) (selected : Finset V) (score tau : ℕ)
    (factor : ℝ) (charge : 2 * selected.card + 2 * (missed edges selected).card ≤ score)
    (approx : (score : ℝ) ≤ factor * (2 * (tau : ℝ))) :
    Covers edges (recover edges selected) ∧ ((recover edges selected).card : ℝ) ≤ factor * tau := by
  sorry

theorem gap_parameter (factor : ℝ) (h : factor < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ factor * ((m : ℝ) / 2 + 1) < (m : ℝ) - 1 := by
  sorry

theorem along (a b : Bool) (xs : List Bool) (h : flips a xs = 0) (m : b ∈ xs) :
    a = b := by
  sorry

theorem paid (a b : Bool) (xs : List Bool) (h : a ≠ b) :
    1 ≤ path a xs b := by
  sorry

theorem twoEnds (xs : List Bool) (m : true ∈ xs) :
    2 ≤ path false xs false := by
  sorry

theorem costAt {V E : Type} [Fintype E] (T : Trace V E) (d : Bool → Bool)
    (e : E) (i : Bool) : path (T.start e i) (T.route e i) (d i) ≤ charge T d := by
  sorry

theorem legalConstant {V E : Type} (H : E → Finset V) (f : V → Bool)
    (g : E → Bool → V) (h : ∀ e i, g e i ∈ H e) : legal H (constantTrace f g) := by
  sorry

theorem free {V E : Type} [Fintype E] (f : V → Bool) (g : E → Bool → V)
    (d : Bool → Bool) (h : ∀ e i, f (g e i) = d i) :
    charge (constantTrace f g) d = 0 := by
  sorry

theorem privateCost {V E : Type} [Fintype V] (T : Trace V E) :
    2 * (active T).card ≤ ∑ v, path false (T.word v) false := by
  sorry

theorem missingCost {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (h : legal H T) : 2 * (absent H T).card ≤ charge T (fun _ => true) := by
  sorry

theorem noPort {V E : Type} [Fintype E] (H : E → Finset V) (T : Trace V E)
    (e : E) (b : ∀ v ∈ H e, true ∉ T.word v) : e ∈ absent H T := by
  sorry

theorem patch {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (h : legal H T) :
    hits H (patched H T) ∧ 2 * (patched H T).card ≤ coverCost T := by
  sorry

theorem coverTrace {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (D : Finset V) (h : hits H D) :
    ∃ T, legal H T ∧ coverCost T = 2 * D.card := by
  sorry

theorem minimumTrace {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (D : Finset V) (hit : hits H D) (least : ∀ d, hits H d → D.card ≤ d.card) :
    IsLeast {s | ∃ T, legal H T ∧ coverCost T = s} (2*D.card) := by
  sorry

theorem transfer {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (s t : ℕ) (α : ℝ)
    (h : legal H T) (cost : coverCost T ≤ s) (ratio : (s:ℝ) ≤ α * (2*t)) :
    hits H (patched H T) ∧ ((patched H T).card : ℝ) ≤ α*t := by
  sorry

theorem extract {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (freeLayer : layer T = 0) :
    proper H (fun v => firstState (T.word v)) := by
  sorry

theorem feasible {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (f : V → Bool) (h : proper H f) :
    ∃ T, legal H T ∧ layer T = 0 := by
  sorry

theorem repeatGap {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (T : Fin k → Trace V E) (s : ℕ) (h : ∀ i, legal H (T i))
    (cover : 1 + (∑ i, layer (T i)) ≤ s) (bad : ¬∃ f, proper H f) :
    1 + k ≤ s := by
  sorry

theorem layerTest {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (pos : 0 < k) :
    (∃ T : Fin k → Trace V E, (∀ i, legal H (T i)) ∧
      1 + (∑ i, layer (T i)) < 1 + k) ↔ ∃ f, proper H f := by
  sorry

theorem pairTest {X : Type} [DecidableEq X] (f : X → Bool) (a b : X) :
    (∀ i, ∃ x ∈ ({a,b} : Finset X), f x = i) ↔ f a ≠ f b := by
  sorry

theorem tripleTest {X : Type} [DecidableEq X] (f : X → Bool) (a b c : X) :
    (∀ i, ∃ x ∈ ({a,b,c} : Finset X), f x = i) ↔ split3 (f a) (f b) (f c) := by
  sorry

theorem clause (a b c : Bool) :
    (∃ t : Bool, split3 a b t ∧ split3 (!t) c false) ↔
      a = true ∨ b = true ∨ c = true := by
  sorry

theorem normalize {X Y : Type} (H : Y → Finset X) (f : X → Bool)
    (h : proper H f) (z : X) : ∃ g, proper H g ∧ g z = false := by
  sorry

theorem polarity {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : Point V C → Bool)
    (h : proper (tests x y z) f) (a : f none = false) :
    f = colouring (fun v => f (some (.inl v,false))) (fun i => f (some (.inr i,false))) := by
  sorry

theorem testLaw {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : V → Bool) (g : C → Bool) :
    proper (tests x y z) (colouring f g) ↔
    ∀ i, split3 (value f (x i)) (value f (y i)) (g i) ∧
      split3 (!(g i)) (value f (z i)) false := by
  sorry

theorem encode {V C : Type} [DecidableEq V] [DecidableEq C] (x y z : C → V × Bool) :
    (∃ f, proper (tests x y z) f) ↔ ∃ f, sat x y z f := by
  sorry

theorem portTest {V E : Type} (H : E → Finset V) (T : Trace V E)
    (h : legal H T) (e : E) :
    conflict H (fun v => firstState (T.word v)) e ≤ toll T e + ∑ v ∈ H e, changes T v := by
  sorry

theorem degreeBound {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (w : V → ℕ) (B : ℕ) (cap : ∀ v, incidence H v ≤ B) :
    (∑ e, ∑ v ∈ H e, w v) ≤ B * ∑ v, w v := by
  sorry

theorem chargeErrors {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) :
    losses H (fun v => firstState (T.word v)) ≤ B * layer T := by
  sorry

theorem linearGap {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (N s : ℕ) (size : N ≤ 24 * Fintype.card E) (cost : 1 + layer T ≤ s) :
    γ * N ≤ 24 * (B:ℝ) * (s-1) := by
  sorry

theorem validOrder {V E : Type} (H : E → Finset V) (occ : V → List (E × Bool))
    (f : V → E → Bool → Bool) (g : E → Bool → V) (r : E → Bool → List Bool)
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (member : ∀ e i, g e i ∈ H e) :
    legal H (orderedTrace occ f g r) := by
  sorry

theorem optimizeRoute {V E : Type} (H : E → Finset V) (f : V → E → Bool → Bool)
    (e : E) (i : Bool) (nonempty : (H e).Nonempty) :
    (∃ v ∈ H e, path (f v e i) [] i = missCost H f e i) ∧
      ∀ v ∈ H e, ∀ r, missCost H f e i ≤ path (f v e i) r i := by
  sorry

theorem exactEnergy {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool)) (f : V → E → Bool → Bool)
    (nonempty : ∀ e, (H e).Nonempty) :
    IsLeast {s | ∃ g r, (∀ e i, g e i ∈ H e) ∧ layer (orderedTrace occ f g r) = s}
      (energy H occ f) := by
  sorry

theorem energyZero {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) :
    (∃ f, energy H occ f = 0) ↔ ∃ g, proper H g := by
  sorry

theorem decision {V C : Type} [DecidableEq V] [DecidableEq C]
    [Fintype (Point V C)] [Fintype (Test V C)] (x y z : C → V × Bool)
    (occ : Point V C → List (Test V C × Bool))
    (listed : ∀ e i v, v ∈ tests x y z e → (e,i) ∈ occ v) :
    (∃ f, 1 + energy (tests x y z) occ f = 1) ↔ ∃ g, sat x y z g := by
  sorry

theorem boundedLoss {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (small : Fintype.card V ≤ 3*Fintype.card E)
    (f : V → E → Bool → Bool) :
    γ * (6 * ((Fintype.card V : ℝ) + Fintype.card E)) ≤
      24 * B * (energy H occ f : ℝ) := by
  sorry

theorem augmented {X Y : Type} (u : X → ℕ) (v : Y → ℕ) (project : Y → X)
    (a : X) (b : Y) (extra : ℕ)
    (lower : ∀ x, u a ≤ u x)
    (upper : ∃ y, v y ≤ u a + extra)
    (back : ∀ y, u (project y) + extra ≤ v y)
    (best : ∀ y, v b ≤ v y) :
    v b = u a + extra ∧
    ∀ y, v y ≤ 2*v b → u (project y) ≤ 2*u a + extra := by
  sorry

theorem labelled {X Y L : Type} (u : X → ℕ) (v : L → Y → ℕ)
    (project : Y → X) (guess : X → L) (alg : L → Y)
    (a best : X) (lift : ∀ x, ∃ y, v (guess x) y ≤ u x)
    (back : ∀ l y, u (project y) ≤ v l y)
    (guarantee : ∀ l y, v l (alg l) ≤ 2*v l y)
    (chosen : ∀ l, u best ≤ u (project (alg l))) :
    u best ≤ 2*u a := by
  sorry

theorem oneRun (s best n b : ℕ) (upper : s ≤ 2*(best+b)) (back : n ≤ s) :
    n ≤ 2*best + 2*b := by
  sorry

end CoverTransfer
