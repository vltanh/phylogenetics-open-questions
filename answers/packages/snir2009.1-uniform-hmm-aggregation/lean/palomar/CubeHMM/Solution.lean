import CubeHMM.Main

/-! Matching proof draft. Source-reviewed only; no Lean kernel run is claimed. -/

namespace CubeHMMChallenge

open CubeHMM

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

theorem symmetric_uniform_iff {I Q : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q CubeHMM.flip ↔
      ∀ x y, q x = q y ↔ Period q (xorCube x y) := by
  exact CubeHMM.symmetric_uniform_iff q

theorem directed_uniform_iff {I Q : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q putEvents ↔
      ∀ x y, q x = q y ↔ ∀ i, Essential q i → x i = y i := by
  exact CubeHMM.directed_uniform_iff q

theorem source_uniform_iff {I Q : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq Q] (q : Cube I → Q) :
    UniformLumpable q sourceEvents ↔
      Function.Injective q ∨ ∀ x y, q x = q y := by
  exact CubeHMM.source_uniform_iff q

theorem periods_closed {I A : Type*} (E : Cube I → A) :
    Period E zeroCube ∧
      ∀ a b, Period E a → Period E b → Period E (xorCube a b) := by
  classical
  exact CubeHMM.periods_closed E

theorem profile_compatible {I A : Type*} [DecidableEq I] (E : Cube I → A) :
    EventCompatible (Profile E) CubeHMM.flip := by
  exact CubeHMM.profile_compatible E

theorem profile_refines {I A : Type*} (E : Cube I → A) {x y : Cube I}
    (hxy : Profile E x = Profile E y) : E x = E y := by
  classical
  exact CubeHMM.profile_refines E hxy

theorem profile_cosets {I A : Type*} (E : Cube I → A) (x y : Cube I) :
    Profile E x = Profile E y ↔ Period E (xorCube x y) := by
  classical
  exact CubeHMM.profile_cosets E x y

theorem profile_coarsest {I A Q : Type*} [Fintype I] [DecidableEq I]
    (E : Cube I → A) (q : Cube I → Q) (hq : EventCompatible q CubeHMM.flip)
    (he : ∀ x y, q x = q y → E x = E y) :
    ∀ x y, q x = q y → Profile E x = Profile E y := by
  exact CubeHMM.profile_coarsest E q hq he

theorem coordinates_minimal {I A Q : Type*} [Fintype I] [DecidableEq I]
    (E : Cube I → A) (s : Finset I) (hs : ∀ i, Essential E i ↔ i ∈ s) :
    EventCompatible (coordinateMap s) putEvents ∧
    (∀ x y, coordinateMap s x = coordinateMap s y → E x = E y) ∧
    (∀ (q : Cube I → Q), EventCompatible q putEvents →
      (∀ x y, q x = q y → E x = E y) →
      ∀ x y, q x = q y → coordinateMap s x = coordinateMap s y) := by
  exact CubeHMM.coordinates_minimal E s hs

theorem descend_events {J X Q : Type*} (q : X → Q) (F : J → X → X)
    (repr : Q → X) (hr : ∀ c, q (repr c) = c) (hc : EventCompatible q F) :
    ∀ j x, q (F j x) = q (F j (repr (q x))) := by
  exact CubeHMM.descend_events q F repr hr hc

theorem likelihood_exact {J X Q : Type*} [Fintype J] [Fintype X]
    [Fintype Q] [DecidableEq Q] (q : X → Q) (F : J → X → X)
    (G : J → Q → Q) (hg : ∀ j x, q (F j x) = G j (q x))
    (sites : List (Site J Q)) (μ : X → ℚ) :
    (∑ x, μ x * backward F (sites.map (liftSite q)) x) =
      ∑ c, pushMass q μ c * backward G sites c := by
  exact CubeHMM.likelihood_exact q F G hg sites μ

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

theorem stacked_display_not_uniform : ¬ UniformLumpable stackedDisplay CubeHMM.flip := by
  exact CubeHMM.stacked_display_not_uniform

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

theorem stacked_clades_not_uniform : ¬ UniformLumpable stackedClades CubeHMM.flip := by
  exact CubeHMM.stacked_clades_not_uniform

end CubeHMMChallenge
