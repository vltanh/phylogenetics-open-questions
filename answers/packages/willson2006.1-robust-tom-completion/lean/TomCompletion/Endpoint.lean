module

public import TomCompletion.WitnessDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace TomCompletion

noncomputable section

variable {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V]

theorem scale_distance (h : V → ℕ) (t : ℝ) (v w : V) :
    originDistance (scaleOrigin h t) v w = natDistance h v w * t := by
  unfold originDistance natDistance
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases he : (s ≤ v ∧ ¬ s ≤ w) ∨ (s ≤ w ∧ ¬ s ≤ v) <;> simp [he, scaleOrigin]

theorem scale_depth (h : V → ℕ) (t : ℝ) (v : V) :
    depth (scaleOrigin h t) v = natDepth h v * t := by
  unfold depth natDepth
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases he : s ≤ v <;> simp [he, scaleOrigin]

theorem scale_fit [OrderBot V] {I : Type*} {α : I → V} {r : I}
    {h : V → ℕ} {m : ℕ} {D : I → I → ℕ} {t : ℝ}
    (ht : 0 < t) (hi : Function.Injective α) (hr : α r = ⊥)
    (hx : Base (Set.range α)) (hb : BreadthTwo (V := V))
    (hg : natGap h m) (hd : closeNat α h D) : fits α r h m D t := by
  have hp (v : V) : 0 < scaleOrigin h t v ↔ 0 < h v := by
    exact (mul_pos_iff_of_pos_right ht).trans Nat.cast_pos
  refine ⟨hi, hr, hx, hb, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [scaleOrigin, hg.1]
  · intro v
    exact mul_nonneg (Nat.cast_nonneg _) ht.le
  · intro v hv
    simp only [hp]
    exact hg.2.2 v hv
  · intro v hv
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hg.2.1 v ((hp v).mp hv))) ht.le
  · intro a b
    rw [scale_distance]
    have bound (s k : ℕ) (hsk : s ≤ k + 1) : (s : ℝ) * t ≤ k * t + t := by
      have hh : (s : ℝ) ≤ (↑(k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsk
      simpa [add_mul] using mul_le_mul_of_nonneg_right hh ht.le
    have h₁ := bound _ _ (hd a b).1
    have h₂ := bound _ _ (hd a b).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

local instance coverDecision {V : Type*} [SemilatticeInf V] [Fintype V] [DecidableLE V]
    (first second : V) : Decidable (first ⋖ second) := by
  letI := decidableLTOfDecidableLE (α := V)
  exact inferInstanceAs (Decidable (first < second ∧ ∀ middle, first < middle → ¬ middle < second))

set_option synthInstance.maxSize 4096 in
theorem endpoint_models {t : ℝ} (ht : 0 < t) :
    fits Star.label .r Star.origins 4 treeData t ∧
    fits Refined.label .r Refined.origins 4 treeData t ∧
    (Star.a ⊓ Star.b ≤ Star.c) ∧ ¬ (Refined.a ⊓ Refined.b ≤ Refined.c) ∧
    Fintype.card Star < Fintype.card Refined := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩ <;>
    apply scale_fit ht <;>
    (try simp only [Base, BreadthTwo, natGap, OneParent, TwoParents, closeNat]) <;> decide +kernel

set_option synthInstance.maxSize 4096 in
theorem weight_models {t : ℝ} (ht : 0 < t) :
    fits Reticulate.label .r Reticulate.origins 6 networkData t ∧
    fits Reticulate.label .r Reticulate.alternate 6 networkData t ∧
    OneParent Reticulate.v Reticulate.t ∧
    TwoParents Reticulate.p Reticulate.q Reticulate.v ∧
    Reticulate.j ⊓ Reticulate.u = Reticulate.t ∧
    Reticulate.k ⊓ Reticulate.u = Reticulate.v := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · apply scale_fit ht <;>
      (try simp only [Base, BreadthTwo, natGap, OneParent, TwoParents, closeNat]) <;> decide +kernel
  · apply scale_fit ht <;>
      (try simp only [Base, BreadthTwo, natGap, OneParent, TwoParents, closeNat]) <;> decide +kernel
  · unfold OneParent
    decide +kernel
  · unfold TwoParents
    decide +kernel

theorem topology_obstruction {t : ℝ} (ht : 0 < t)
    (f : (Tripod → Tripod → ℝ) → ℕ) :
    let D := fun first second => treeData first second * t
    fits Star.label .r Star.origins 4 treeData t ∧
    fits Refined.label .r Refined.origins 4 treeData t ∧
    (f D ≠ Fintype.card Star ∨ f D ≠ Fintype.card Refined) := by
  obtain ⟨hs, hr, _, _, hc⟩ := endpoint_models ht
  exact ⟨hs, hr, or_iff_not_imp_left.mpr fun e e' => hc.ne ((not_not.mp e).symm.trans e')⟩

theorem weight_values (t : ℝ) :
    scaleOrigin Reticulate.origins t Reticulate.v = 0 ∧
    scaleOrigin Reticulate.alternate t Reticulate.v = 6 * t ∧
    scaleOrigin Reticulate.origins t Reticulate.t -
      scaleOrigin Reticulate.alternate t Reticulate.t = 4 * t ∧
    depth (scaleOrigin Reticulate.origins t) Reticulate.t -
      depth (scaleOrigin Reticulate.alternate t) Reticulate.t = 3 * t := by
  have h₁ : natDepth Reticulate.origins Reticulate.t = 48 := by decide +kernel
  have h₂ : natDepth Reticulate.alternate Reticulate.t = 45 := by decide +kernel
  rw [scale_depth, scale_depth, h₁, h₂]
  simp [scaleOrigin, Reticulate.origins, Reticulate.alternate]
  constructor <;> ring

theorem two_point_error {x y e : ℝ} (h : x - y = 2 * e) (z : ℝ) :
    e ≤ |z - x| ∨ e ≤ |z - y| := by
  by_cases hx : e ≤ |z - x|
  · exact .inl hx
  · right
    linarith [(abs_lt.mp (lt_of_not_ge hx)).1, le_abs_self (z - y)]

theorem weight_obstruction {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    let h := scaleOrigin Reticulate.origins t
    let h' := scaleOrigin Reticulate.alternate t
    fits Reticulate.label .r Reticulate.origins 6 networkData t ∧
    fits Reticulate.label .r Reticulate.alternate 6 networkData t ∧
    (h Reticulate.v = 0 ∧ 0 < h' Reticulate.v) ∧
    (3 * t ≤ |a - h Reticulate.v| ∨ 3 * t ≤ |a - h' Reticulate.v|) ∧
    (2 * t ≤ |b - h Reticulate.t| ∨ 2 * t ≤ |b - h' Reticulate.t|) ∧
    (3 * t / 2 ≤ |c - depth h Reticulate.t| ∨ 3 * t / 2 ≤ |c - depth h' Reticulate.t|) := by
  obtain ⟨hf, hf', _⟩ := weight_models ht
  obtain ⟨h₀, h₆, h₄, h₃⟩ := weight_values t
  refine ⟨hf, hf', ⟨h₀, by linarith⟩, or_comm.mp (two_point_error ?_ a),
    two_point_error ?_ b, two_point_error ?_ c⟩ <;> linarith

end

end TomCompletion
