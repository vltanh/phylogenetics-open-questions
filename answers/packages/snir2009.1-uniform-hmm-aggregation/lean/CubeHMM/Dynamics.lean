module

public import CubeHMM.Defs

@[expose] public section

namespace CubeHMM

variable {J X Q : Type*}

/-- Once the finite event certificate holds, block equality is coefficientwise:
there is no bound or sign restriction on the weights in this algebraic identity. -/
theorem events_mass_eq [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (hc : EventCompatible q F)
    (w : J → ℚ) (x y : X) (hxy : q x = q y) (c : Q) :
    lazyMass q F w x c = lazyMass q F w y c := by
  unfold lazyMass
  rw [hxy]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hc j x y hxy]

/-- Independent variation is equivalent to a finite collection of deterministic tests.
The reverse direction uses only a single event of probability 1/4. -/
theorem uniform_iff_events [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) :
    UniformLumpable q F ↔ EventCompatible q F := by
  classical
  constructor
  · intro hu j x y hxy
    let w : J → ℚ := fun k => if k = j then 1 / 4 else 0
    have hw : Admissible w := by
      constructor
      · intro k
        dsimp [w]
        split_ifs <;> norm_num
      · simp [w]
    have h := hu w hw x y hxy (q (F j x))
    by_contra hn
    have hn' : q (F j y) ≠ q (F j x) := Ne.symm hn
    have hsum (z : X) :
        (∑ k, w k * indicator (q (F k z)) (q (F j x))) =
          (1 / 4 : ℚ) * indicator (q (F j z)) (q (F j x)) := by
      rw [Finset.sum_eq_single j]
      · simp [w]
      · intro k _ hkj
        simp [w, hkj]
      · simp
    unfold lazyMass at h
    rw [hsum x, hsum y, hxy] at h
    norm_num [indicator, hn'] at h
  · intro hc w hw x y hxy c
    exact events_mass_eq q F hc w x y hxy c

theorem mass_nonnegative [Fintype J] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (w : J → ℚ) (hw : Admissible w)
    (x : X) (c : Q) : 0 ≤ lazyMass q F w x c := by
  have hi : ∀ a : Q, 0 ≤ indicator a c := by
    intro a
    unfold indicator
    split_ifs <;> norm_num
  apply add_nonneg
  · exact mul_nonneg (by linarith [hw.2]) (hi _)
  · exact Finset.sum_nonneg (fun j hj => mul_nonneg (hw.1 j) (hi _))

theorem sum_indicator [Fintype Q] [DecidableEq Q] (a : Q) :
    (∑ c, indicator a c) = 1 := by
  simp [indicator]

theorem mass_sum_one [Fintype J] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (w : J → ℚ) (x : X) :
    (∑ c, lazyMass q F w x c) = 1 := by
  calc
    (∑ c, lazyMass q F w x c) =
        (1 - ∑ j, w j) * (∑ c, indicator (q x) c) +
          ∑ c, ∑ j, w j * indicator (q (F j x)) c := by
      simp only [lazyMass, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 - ∑ j, w j) * (∑ c, indicator (q x) c) +
          ∑ j, ∑ c, w j * indicator (q (F j x)) c := by
      rw [Finset.sum_comm]
    _ = 1 := by
      simp only [← Finset.mul_sum, sum_indicator, mul_one]
      ring

/-- A representative for each attained block gives actual descended event maps. -/
theorem descend_events (q : X → Q) (F : J → X → X) (repr : Q → X)
    (hr : ∀ c, q (repr c) = c) (hc : EventCompatible q F) :
    ∀ j x, q (F j x) = q (F j (repr (q x))) := by
  intro j x
  exact hc j x (repr (q x)) (hr (q x)).symm

/-- Site weights and emissions may change at every position. No stationarity or
uniform initial law is used. The identity is algebraic, so no positivity assumption
is needed here. -/
theorem backward_lift [Fintype J] (q : X → Q)
    (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x)) (sites : List (Site J Q)) :
    ∀ x, backward F (sites.map (liftSite q)) x = backward G sites (q x) := by
  induction sites with
  | nil => intro x; rfl
  | cons a sites ih =>
      intro x
      simp only [List.map_cons, backward, liftSite]
      rw [ih x]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (F j x), hg j x]

theorem push_pairing [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (μ : X → ℚ) (v : Q → ℚ) :
    (∑ c, pushMass q μ c * v c) = ∑ x, μ x * v (q x) := by
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp [ite_mul]

/-- Exact full likelihood after aggregating any initial mass, for every sequence. -/
theorem likelihood_exact [Fintype J] [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (F : J → X → X) (G : J → Q → Q)
    (hg : ∀ j x, q (F j x) = G j (q x))
    (sites : List (Site J Q)) (μ : X → ℚ) :
    (∑ x, μ x * backward F (sites.map (liftSite q)) x) =
      ∑ c, pushMass q μ c * backward G sites c := by
  calc
    (∑ x, μ x * backward F (sites.map (liftSite q)) x) =
        ∑ x, μ x * backward G sites (q x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [backward_lift q F G hg sites x]
    _ = ∑ c, pushMass q μ c * backward G sites c :=
      (push_pairing q μ (backward G sites)).symm

end CubeHMM
