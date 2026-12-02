module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace StructurePair

variable {C Ω : Type*} [Fintype C] [DecidableEq C] [Fintype Ω]

abbrev Move := Fin 3

def consumed (e : Move) : ℕ × ℕ :=
  if e = 0 then (1, 1) else if e = 1 then (1, 0) else (0, 1)

noncomputable def matchEmission (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (x y : Ω) : ℝ :=
  ∑ a, π a * left a x * right a y

noncomputable def singleEmission (π : Ω → ℝ) (branch : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ a, π a * branch a x

noncomputable def resetMatrix (ρ : ℝ) (w : C → ℝ) (c d : C) : ℝ :=
  (if c = d then 1 - ρ else 0) + ρ * w d

noncomputable def forwardDense (ρ : ℝ) (w v : C → ℝ) (d : C) : ℝ :=
  ∑ c, v c * resetMatrix ρ w c d

noncomputable def forwardReset (ρ : ℝ) (w v : C → ℝ) (d : C) : ℝ :=
  (1 - ρ) * v d + ρ * w d * ∑ c, v c

noncomputable def backwardDense (ρ : ℝ) (w u : C → ℝ) (c : C) : ℝ :=
  ∑ d, resetMatrix ρ w c d * u d

noncomputable def backwardReset (ρ : ℝ) (w u : C → ℝ) (c : C) : ℝ :=
  (1 - ρ) * u c + ρ * ∑ d, w d * u d

structure Stage (C : Type*) [Fintype C] where
  w : C → ℝ
  w_nonneg : ∀ c, 0 ≤ w c
  w_sum : ∑ c, w c = 1
  ρ : ℝ
  ρ_lower : 0 ≤ ρ
  ρ_upper : ρ ≤ 1
  start : Move → ℝ
  start_nonneg : ∀ f, 0 ≤ start f
  start_sum : ∑ f, start f = 1
  move : Move → Move → ℝ
  move_nonneg : ∀ e f, 0 ≤ move e f
  move_substochastic : ∀ e, ∑ f, move e f < 1
  emit : Move → C → ℕ → ℕ → ℝ
  emit_nonneg : ∀ e c i j, 0 ≤ emit e c i j

noncomputable def Stage.stop (S : Stage C) (e : Move) : ℝ :=
  1 - ∑ f, S.move e f

noncomputable def grid
    (contraction : ℝ → (C → ℝ) → (C → ℝ) → C → ℝ) (S : Stage C) :
    ℕ → ℕ → ℕ → Move → C → ℝ
  | 0, _, _, _, _ => 0
  | fuel + 1, i, j, f, d =>
    let Δ := consumed f
    if Δ.1 ≤ i ∧ Δ.2 ≤ j then
      let a := i - Δ.1
      let b := j - Δ.2
      let init := if a = 0 ∧ b = 0 then S.start f * S.w d else 0
      let v := fun c => ∑ e, grid contraction S fuel a b e c * S.move e f
      S.emit f d i j * (init + contraction S.ρ S.w v d)
    else 0

noncomputable def alignmentMass (S : Stage C) (m n : ℕ) : ℝ :=
  ∑ e : Move, ∑ c : C, S.stop e * grid forwardReset S (m + n) m n e c

noncomputable def pathProbability (S : Stage C) (target : ℕ × ℕ) :
    (ℕ × ℕ) → Option (Move × C) → List (Move × C) → ℝ
  | cell, prev, [] =>
    if cell = target then prev.elim 0 (fun x => S.stop x.1) else 0
  | (i, j), prev, (f, d) :: rest =>
    let Δ := consumed f
    let next := (i + Δ.1, j + Δ.2)
    let weight := prev.elim (S.start f * S.w d)
      (fun (e, c) => S.move e f * resetMatrix S.ρ S.w c d)
    weight * S.emit f d next.1 next.2 *
      pathProbability S target next (some (f, d)) rest

noncomputable def explicitMass (S : Stage C) (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + n + 1), ∑ path : Fin k → Move × C,
    pathProbability S (m, n) (0, 0) none (List.ofFn path)

end StructurePair
-- END SHARED DEFINITIONS

open scoped BigOperators

namespace StructurePairChallenge

open StructurePair

variable {C Ω : Type*} [Fintype C] [DecidableEq C] [Fintype Ω]

theorem match_total (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hπ : (∑ a, π a) = 1) (hL : ∀ a, ∑ x, left a x = 1)
    (hR : ∀ a, ∑ x, right a x = 1) :
    (∑ x, ∑ y, matchEmission π left right x y) = 1 := by
  sorry

theorem match_marginal (π : Ω → ℝ) (left right : Ω → Ω → ℝ)
    (hL : ∀ x, singleEmission π left x = π x) (hR : ∀ a, ∑ y, right a y = 1)
    (x : Ω) :
    (∑ y, matchEmission π left right x y) = π x := by
  sorry

theorem forward_reset (ρ : ℝ) (w v : C → ℝ) (d : C) :
    forwardDense ρ w v d = forwardReset ρ w v d := by
  sorry

theorem backward_reset (ρ : ℝ) (w u : C → ℝ) (c : C) :
    backwardDense ρ w u c = backwardReset ρ w u c := by
  sorry

theorem viterbi_reset [Nonempty C] (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (w v : C → ℝ) (hw : ∀ c, 0 ≤ w c) (hv : ∀ c, 0 ≤ v c) (d : C) :
    (Finset.univ.sup' Finset.univ_nonempty fun c => v c * resetMatrix ρ w c d) =
      max ((1 - ρ + ρ * w d) * v d)
        (ρ * w d * Finset.univ.sup' Finset.univ_nonempty v) := by
  sorry

theorem grid_equivalent (S : Stage C) (fuel i j : ℕ) (f : Move) (d : C) :
    grid forwardReset S fuel i j f d = grid forwardDense S fuel i j f d := by
  sorry

theorem path_sum_exact (S : Stage C) (m n : ℕ) :
    alignmentMass S m n = explicitMass S m n := by
  sorry

end StructurePairChallenge
