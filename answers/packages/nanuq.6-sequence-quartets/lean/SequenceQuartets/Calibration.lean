module

public import SequenceQuartets.Sampling
public import SequenceQuartets.Decode

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

variable [Fintype J]

omit [DecidableEq X] in
/-- The error radius inverts the simultaneous risk bound. -/
theorem calibrate [Nonempty X] [Nonempty J] (hv : 0 < scale w)
    {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1) :
    risk X J w (cutoff X J w α) = α := by
  let m := 2 * (Fintype.card X : ℝ)^2 * Fintype.card J
  have hx : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hj : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hm : 1 ≤ m := by
    unfold m
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hx)) hj
  have hl := Real.log_nonneg ((one_le_div hα).mpr (h1.trans hm))
  have ha : 0 < m / α := lt_of_lt_of_le zero_lt_one ((one_le_div hα).mpr (h1.trans hm))
  have he : -2 * (cutoff X J w α)^2 / scale w = -Real.log (m / α) := by
    change -2 * (Real.sqrt (scale w / 2 * Real.log (m / α)))^2 / scale w = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  change m * Real.exp (-2 * (cutoff X J w α)^2 / scale w) = _
  rw [he, Real.exp_neg, Real.exp_log ha]
  have hm0 := zero_lt_one.trans_le hm
  field_simp

theorem confidence (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (h : Model N F p none) (sample : Sampling P w Y F) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ∃ q : Finset X, q.card = 4 ∧
      ¬ region p r (estimate w Y z) q (networkClass N q)} ≤ risk X J w r := by
  refine (measureReal_mono ?_).trans (uniform_error sample r hr)
  rintro z ⟨q, hq, hfail⟩ ha
  exact hfail (contains hN hBin hLevel h ha hq)

theorem recovery (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (r : ℝ) (hr : 0 ≤ r)
    (h : Model N F p (some r)) (sample : Sampling P w Y F) :
    P.real {z | ¬ Recovered hN hX (inference p r (estimate w Y z))} ≤ risk X J w r := by
  refine (measureReal_mono ?_).trans (uniform_error sample r hr)
  exact fun _ hf ha => hf (decode hN hBin hLevel hX h ha)

theorem finite_alignment (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) {α : ℝ} (hα : 0 < α) (h1 : α ≤ 1)
    (sample : Sampling P w Y F) :
    P.real {z |
      (Model N F p none → ∀ q : Finset X, q.card = 4 →
        region p (cutoff X J w α) (estimate w Y z) q (networkClass N q)) ∧
      (Model N F p (some (cutoff X J w α)) →
        Recovered hN hX (inference p (cutoff X J w α) (estimate w Y z)))} ≥ 1 - α := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := ⟨p⟩
  let A := {z | Accurate (cutoff X J w α) (estimate w Y z) F}
  have hb : P.real Aᶜ ≤ α :=
    (uniform_error sample _ (Real.sqrt_nonneg _)).trans_eq (calibrate (scale_positive sample) hα h1)
  have hu := measureReal_union_le (μ := P) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at hu
  have hl : 1 - α ≤ P.real A := by linarith
  exact hl.trans (measureReal_mono fun _ ha =>
    ⟨fun h _ hq => contains hN hBin hLevel h ha hq,
      fun h => decode hN hBin hLevel hX h ha⟩)

end SequenceQuartets
