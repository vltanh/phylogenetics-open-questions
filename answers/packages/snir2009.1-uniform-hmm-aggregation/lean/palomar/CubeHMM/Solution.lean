module

public import CubeHMM

@[expose] public section

namespace CubeHMMChallenge
open CubeHMM
open scoped Classical

theorem uniform_iff_events {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) :
    UniformLumpable q F ↔ EventCompatible q F := by
  exact CubeHMM.uniform_iff_events q F

theorem events_mass_eq {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (hc : EventCompatible q F)
    (w : J → ℚ) (x y : X) (hxy : q x = q y) (c : Q) :
    lazyMass q F w x c = lazyMass q F w y c := by
  exact CubeHMM.events_mass_eq q F hc w x y hxy c

theorem mass_nonnegative {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (w : J → ℚ) (hw : Admissible w)
    (x : X) (c : Q) : 0 ≤ lazyMass q F w x c := by
  exact CubeHMM.mass_nonnegative q F w hw x c

theorem mass_sum_one {J X Q : Type*} [Fintype J] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (w : J → ℚ) (x : X) :
    (∑ c, lazyMass q F w x c) = 1 := by
  exact CubeHMM.mass_sum_one q F w x

theorem positive_iff_events {J X Q : Type*} [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) :
    (∀ (w : J → ℚ), (∀ j, 0 < w j) → (∑ j, w j) < 1 / 4 → ∀ x y,
      q x = q y → ∀ c, lazyMass q F w x c = lazyMass q F w y c) ↔ EventCompatible q F := by
  exact CubeHMM.positive_iff_events q F

theorem source_row_mass {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q]
    (q : Cube I → Q) (w : Cube I × I → ℚ) (x : Cube I) (c : Q) :
    lazyMass q sourceEvents w x c =
      (1 - ∑ i, w (x, i)) * indicator (q x) c +
        ∑ i, w (x, i) * indicator (q (CubeHMM.flip i x)) c := by
  exact CubeHMM.source_row_mass q w x c

theorem symmetric_uniform_iff {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q CubeHMM.flip ↔
      ∀ x y, q x = q y ↔ Period q (xorCube x y) := by
  exact CubeHMM.symmetric_uniform_iff q

theorem directed_uniform_iff {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q putEvents ↔
      ∀ x y, q x = q y ↔ ∀ i, Essential q i → x i = y i := by
  exact CubeHMM.directed_uniform_iff q

theorem source_uniform_iff {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q sourceEvents ↔
      Function.Injective q ∨ ∀ x y, q x = q y := by
  exact CubeHMM.source_uniform_iff q

theorem periods_closed {I A : Type*} (E : Cube I → A) :
    Period E zeroCube ∧
      ∀ a b, Period E a → Period E b → Period E (xorCube a b) := by
  exact CubeHMM.periods_closed E

theorem profile_compatible {I A : Type*} [DecidableEq I] (E : Cube I → A) :
    EventCompatible (Profile E) CubeHMM.flip := by
  exact CubeHMM.profile_compatible E

theorem profile_refines {I A : Type*} (E : Cube I → A) {x y : Cube I}
    (hxy : Profile E x = Profile E y) : E x = E y := by
  exact CubeHMM.profile_refines E hxy

theorem profile_cosets {I A : Type*} (E : Cube I → A) (x y : Cube I) :
    Profile E x = Profile E y ↔ Period E (xorCube x y) := by
  exact CubeHMM.profile_cosets E x y

theorem profile_coarsest {I A Q : Type*} [Fintype I] [DecidableEq I] (E : Cube I → A) (q : Cube I → Q)
    (hq : EventCompatible q CubeHMM.flip)
    (he : ∀ x y, q x = q y → E x = E y) :
    ∀ x y, q x = q y → Profile E x = Profile E y := by
  exact CubeHMM.profile_coarsest E q hq he

theorem profile_by_pairing {I A : Type*} [DecidableEq I] (E : Cube I → A) (order : List I)
    (all : ∀ i, i ∈ order)
    (x y : Cube I) : refinesAlong E order x y ↔ Profile E x = Profile E y := by
  exact CubeHMM.profile_by_pairing E order all x y

theorem coordinates_minimal {I A Q : Type*} [Fintype I] [DecidableEq I] (E : Cube I → A) (s : Finset I)
    (hs : ∀ i, Essential E i ↔ i ∈ s) :
    EventCompatible (coordinateMap s) putEvents ∧
    (∀ x y, coordinateMap s x = coordinateMap s y → E x = E y) ∧
    (∀ (q : Cube I → Q), EventCompatible q putEvents →
      (∀ x y, q x = q y → E x = E y) →
      ∀ x y, q x = q y → coordinateMap s x = coordinateMap s y) := by
  exact CubeHMM.coordinates_minimal E s hs

theorem descend_events {J X Q : Type*} (q : X → Q) (F : J → X → X) (repr : Q → X)
    (hr : ∀ c, q (repr c) = c) (hc : EventCompatible q F) :
    ∀ j x, q (F j x) = q (F j (repr (q x))) := by
  exact CubeHMM.descend_events q F repr hr hc

theorem backward_lift {J X Q : Type*} [Fintype J] (q : X → Q)
    (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x)) (sites : List (Site J Q)) :
    ∀ x, backward F (sites.map (liftSite q)) x = backward G sites (q x) := by
  exact CubeHMM.backward_lift q F G hg sites

theorem likelihood_exact {J X Q : Type*} [Fintype J] [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x))
    (sites : List (Site J Q)) (μ : X → ℚ) :
    (∑ x, μ x * backward F (sites.map (liftSite q)) x) =
      ∑ c, pushMass q μ c * backward G sites c := by
  exact CubeHMM.likelihood_exact q F G hg sites μ

theorem event_row_lift {X Q : Type*} [Fintype X] [DecidableEq Q] {J : Type*} [Fintype J] [DecidableEq X]
    (q : X → Q) (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x)) (w : J → ℝ) (x : X) :
    lump q (realRow F w x) = realRow G w (q x) := by
  exact CubeHMM.event_row_lift q F G hg w x

theorem advance_quotient {X Q : Type*} [Fintype X] [DecidableEq Q] [Fintype Q] (q : X → Q) (a : Frame X)
    (b : Frame Q)
    (h : compatibleSite q a b) (p : X → ℝ) :
    lump q (advance a p) = advance b (lump q p) := by
  exact CubeHMM.advance_quotient q a b h p

theorem full_quotient {X Q : Type*} [Fintype X] [DecidableEq Q] [Fintype Q] (q : X → Q)
    (r : List (Frame X)) (s : List (Frame Q))
    (h : List.Forall₂ (compatibleSite q) r s) (p : X → ℝ) :
    full r p = full s (lump q p) := by
  exact CubeHMM.full_quotient q r s h p

theorem stacked_display_table :
    stackedDisplay (twoBits false false) =
      some (.join (.join (.join (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)) ∧
    stackedDisplay (twoBits true false) =
      some (.join (.join (.leaf 0) (.join (.leaf 1) (.leaf 3))) (.leaf 2)) ∧
    stackedDisplay (twoBits false true) =
      some (.join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))) ∧
    stackedDisplay (twoBits true true) =
      some (.join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))) := by
  exact CubeHMM.stacked_display_table

theorem sameTree_invariants {a b : LeafTree} (h : SameTree a b) :
    leafSet a = leafSet b ∧ clades a = clades b := by
  exact CubeHMM.sameTree_invariants h

theorem stacked_clades_table :
    stackedClades (twoBits false false) =
      {({0, 3} : Finset (Fin 4)), {0, 1, 3}, Finset.univ} ∧
    stackedClades (twoBits true false) =
      {({1, 3} : Finset (Fin 4)), {0, 1, 3}, Finset.univ} ∧
    stackedClades (twoBits false true) =
      {({0, 1} : Finset (Fin 4)), {2, 3}, Finset.univ} ∧
    stackedClades (twoBits true true) =
      {({0, 1} : Finset (Fin 4)), {2, 3}, Finset.univ} := by
  exact CubeHMM.stacked_clades_table

theorem stacked_display_not_uniform :
    ¬ UniformLumpable stackedDisplay CubeHMM.flip := by
  exact CubeHMM.stacked_display_not_uniform

theorem stacked_clades_not_uniform :
    ¬ UniformLumpable stackedClades CubeHMM.flip := by
  exact CubeHMM.stacked_clades_not_uniform

theorem positive_stack (w : Fin 2 → ℚ) (h : 0 < w 1) :
    lazyMass stackedClades CubeHMM.flip w (twoBits false true) (stackedClades (twoBits false false)) =
      w 1 ∧
    lazyMass stackedClades CubeHMM.flip w (twoBits true true) (stackedClades (twoBits false false)) = 0 ∧
    0 <
      w 1 := by
  exact CubeHMM.positive_stack w h

theorem advance_interval {X : Type*} [Fintype X] (a : Frame X) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) * a.lo ≤ (∑ y, advance a p y) ∧
      (∑ y, advance a p y) ≤ (∑ x, p x) * a.hi := by
  exact CubeHMM.advance_interval a p hp

theorem suffix_interval {X : Type*} [Fintype X] (r : List (Frame X)) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    (∑ x, p x) * envelope Frame.lo r ≤ full r p ∧
      full r p ≤ (∑ x, p x) * envelope Frame.hi r := by
  exact CubeHMM.suffix_interval r p hp

theorem full_add {X : Type*} [Fintype X] (r : List (Frame X)) (p q : X → ℝ) :
    full r (p + q) = full r p + full r q := by
  exact CubeHMM.full_add r p q

theorem beam_interval {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    estimate Frame.lo r p ≤ full r p ∧ full r p ≤ estimate Frame.hi r p := by
  exact CubeHMM.beam_interval r p hp

theorem estimate_exact {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (h : ∀ a ∈ r, a.active = Finset.univ) (c : Frame X → ℝ) :
    estimate c r p = full r p := by
  exact CubeHMM.estimate_exact r p h c

theorem strict_gain {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (r : List (Frame X)) (s : List (Frame Y)) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (h : estimate Frame.hi r p < estimate Frame.lo s q) :
    full r p < full s q := by
  exact CubeHMM.strict_gain r s p q hp hq h

theorem best_lower {C : Type*} {X : C → Type*}
    [∀ c, Fintype (X c)] [∀ c, DecidableEq (X c)]
    (r : ∀ c, List (Frame (X c))) (p : ∀ c, X c → ℝ)
    (hp : ∀ c x, 0 ≤ p c x) (M : Finset C) (hn : M.Nonempty) :
    ∃ w ∈ M, ∀ c ∈ M,
      estimate Frame.lo (r c) (p c) ≤ estimate Frame.lo (r w) (p w) ∧
      full (r c) (p c) - full (r w) (p w) ≤
        estimate Frame.hi (r c) (p c) - estimate Frame.lo (r w) (p w) ∧
      full (r c) (p c) - full (r w) (p w) ≤
        estimate Frame.hi (r c) (p c) - estimate Frame.lo (r c) (p c) := by
  exact CubeHMM.best_lower r p hp M hn

theorem sparse_update {X : Type*} [Fintype X] [DecidableEq X] (a : Frame X) (p : X → ℝ)
    (edge : X → Finset X)
    (h : ∀ x y, a.move x y ≠ 0 → y ∈ edge x) (y : X) :
    advance a (restrictMass a.active p) y =
      (∑ x ∈ a.active, p x * a.move x y) * a.emit y ∧
    (y ∉ frontier a.active edge → advance a (restrictMass a.active p) y = 0) := by
  exact CubeHMM.sparse_update a p edge h y

theorem frontier_bound {X : Type*} [DecidableEq X] (A : Finset X) (edge : X → Finset X) (d : ℕ)
    (h : ∀ x ∈ A, (edge x).card ≤ d) :
    (frontier A edge).card ≤ A.card * d := by
  exact CubeHMM.frontier_bound A edge d h

theorem cube_frontier {I : Type*} [Fintype I] [DecidableEq I] (A : Finset (Cube I)) :
    (frontier A nextCodes).card ≤ A.card * (Fintype.card I + 1) := by
  exact CubeHMM.cube_frontier A

theorem walks_length {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (xs : List X) :
    xs ∈ walks n ↔ xs.length = n := by
  exact CubeHMM.walks_length n xs

theorem forward_paths {X : Type*} [Fintype X] [DecidableEq X] (cut : Bool) (r : List (Frame X))
    (p : X → ℝ) :
    (∑ x, ∑ xs ∈ walks r.length, maskPath cut r p x xs) =
      if cut then retained r p else full r p := by
  exact CubeHMM.forward_paths cut r p

theorem retained_le_full {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) :
    retained r p ≤ full r p := by
  exact CubeHMM.retained_le_full r p hp

theorem discarded_path {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x : X) (xs : List X) (h : ¬ survives r x xs) :
    pathWeight r p x xs + retained r p ≤ full r p := by
  exact CubeHMM.discarded_path r p hp x xs h

theorem decode_exact {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ z, 0 ≤ p z) (x : X) (xs : List X)
    (hs : survives r x xs)
    (hm : ∀ y ys, survives r y ys → pathWeight r p y ys ≤ pathWeight r p x xs)
    (hc : estimate Frame.hi r p - retained r p ≤ pathWeight r p x xs) :
    survives r x xs ∧ ∀ y ys, pathWeight r p y ys ≤ pathWeight r p x xs := by
  exact CubeHMM.decode_exact r p hp x xs hs hm hc

theorem statistic_bounds {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (g : X → List X → ℝ) (hg : ∀ x xs, 0 ≤ g x xs ∧ g x xs ≤ 1) :
    0 ≤ statistic true g r p ∧ statistic true g r p ≤ retained r p ∧
    statistic true g r p ≤ statistic false g r p ∧
    statistic false g r p - statistic true g r p ≤ full r p - retained r p := by
  exact CubeHMM.statistic_bounds r p hp g hg

theorem posterior_error {X : Type*} [Fintype X] [DecidableEq X] (r : List (Frame X)) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (g : X → List X → ℝ) (hg : ∀ x xs, 0 ≤ g x xs ∧ g x xs ≤ 1)
    (hk : 0 < retained r p) :
    |statistic false g r p / full r p - statistic true g r p / retained r p| ≤
      (estimate Frame.hi r p - retained r p) / estimate Frame.hi r p := by
  exact CubeHMM.posterior_error r p hp g hg hk

theorem mixture_interval {I Z : Type*} [Fintype I] [Fintype Z] (w : Z → ℝ)
    (f : Z → I → ℝ) (l u : I → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (hl : ∀ i, 0 ≤ l i) (hf : ∀ z i, l i ≤ f z i ∧ f z i ≤ u i) :
    (∏ i, l i) ≤ ∑ z, w z * (∏ i, f z i) ∧
      (∑ z, w z * (∏ i, f z i)) ≤ ∏ i, u i := by
  exact CubeHMM.mixture_interval w f l u hw hs hl hf

theorem prune_mono {I S : Type*} [Fintype S] (T : Backbone I S) (hT : nonnegativeTree T) (f g : I → S → ℝ)
    (h : ∀ i t, 0 ≤ f i t ∧ f i t ≤ g i t) (s : S) :
    0 ≤ prune f T s ∧ prune f T s ≤ prune g T s := by
  exact CubeHMM.prune_mono T hT f g h s

theorem backbone_interval {I S : Type*} [Fintype S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (T : Backbone I S) (hT : nonnegativeTree T)
    (m : I → Bool → S → ℝ) (hm : ∀ i b t, 0 ≤ m i b t) (x : Cube I) :
    rootScore w T (fun i s => min (m i false s) (m i true s)) ≤
      rootScore w T (fun i s => m i (x i) s) ∧
    rootScore w T (fun i s => m i (x i) s) ≤
      rootScore w T (fun i s => max (m i false s) (m i true s)) := by
  exact CubeHMM.backbone_interval w hw T hT m hm x

end CubeHMMChallenge
