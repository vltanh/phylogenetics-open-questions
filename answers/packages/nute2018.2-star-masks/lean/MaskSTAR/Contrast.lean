module
public import MaskSTAR.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem cancel (S : Finset α) (f : Finset α → ℝ) (a : α) (ha : a ∈ S)
    (invariant : ∀ B, f (insert a B) = f B) : alt S f = 0 := by
  have h : a ∉ S.erase a := notMem_erase a S
  unfold alt
  conv_lhs => arg 1; rw [← insert_erase ha]
  rw [sum_powerset_insert h, ← sum_add_distrib]
  apply sum_eq_zero
  intro B hB
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hB) h), invariant, pow_succ]
  ring

theorem targetAlt (S : Finset α) (hs : S.Nonempty) (c : ℝ) :
    alt S (target c) = -c := by
  obtain ⟨a, ha⟩ := hs
  have h := cancel S (fun _ => c) a ha (fun _ => rfl)
  have eq : (∑ B ∈ S.powerset, (if B = ∅ then c else 0)) = c := by simp
  unfold alt at *
  calc
    _ = (∑ B ∈ S.powerset, (-1:ℝ)^B.card*c) -
        ∑ B ∈ S.powerset, (if B = ∅ then c else 0) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro B _
      by_cases e : B = ∅ <;> simp [target, e]
    _ = _ := by rw [h, eq, zero_sub]

theorem hidden (S M : Finset α) (f : Finset α → ℝ) (h : ¬ S ⊆ M) :
    alt S (fun B => f (B ∩ M)) = 0 := by
  obtain ⟨a, ha, hm⟩ := not_subset.mp h
  refine cancel S _ a ha fun B => congrArg f ?_
  ext i
  by_cases e : i = a
  · subst i
    simp [hm]
  simp [e]

theorem maskAlt (U S : Finset α) (P : Finset α → ℝ) (w : Finset α → Finset α → ℝ) :
    alt S (response U P w) =
      ∑ M ∈ U.powerset, if S ⊆ M then P M * alt S (w M) else 0 := by
  unfold response alt
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  calc
    _ = P M * alt S (fun B => w M (B ∩ M)) := by
      rw [alt, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      split
      next h =>
        unfold alt
        rw [mul_sum]
        apply sum_congr rfl
        intro B hb
        simp only [inter_eq_left.mpr ((mem_powerset.mp hb).trans h)]
      next h => rw [hidden S M _ h, mul_zero]

theorem complete (U : Finset α) (hu : U.Nonempty) (P : Finset α → ℝ)
    (w : Finset α → Finset α → ℝ) (c : ℝ)
    (eq : ∀ B ⊆ U, response U P w B = target c B) :
    P U * alt U (w U) = -c := by
  have e : alt U (response U P w) = alt U (target c) := by
    apply sum_congr rfl
    intro B hb
    rw [eq B (mem_powerset.mp hb)]
  rw [maskAlt, targetAlt U hu, sum_eq_single U] at e
  · simpa using e
  · intro M hm ne
    rw [ite_eq_right (fun h => ne (Subset.antisymm (mem_powerset.mp hm) h))]
  simp

end MaskSTAR
