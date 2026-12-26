module
public import MaskSTAR.Cost
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

theorem inject (U : Finset α) (f g : Finset α → ℝ)
    (h : ∀ S ⊆ U, alt S f = alt S g) (B : Finset α) (sub : B ⊆ U) :
    f B = g B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have e := h B sub
    unfold alt at e
    have hb : B ∈ B.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ hb, ← sum_erase_add _ (fun R => (-1:ℝ)^R.card*g R) hb] at e
    have eq : ∑ R ∈ B.powerset.erase B, (-1:ℝ)^R.card * f R =
        ∑ R ∈ B.powerset.erase B, (-1:ℝ)^R.card * g R := by
      apply sum_congr rfl
      intro R hr
      obtain ⟨ne, hs⟩ := mem_erase.mp hr
      have d := mem_powerset.mp hs
      rw [ih R (Finset.ssubset_iff_subset_ne.mpr ⟨d, ne⟩) (d.trans sub)]
    rw [eq] at e
    exact mul_left_cancel₀ (by simp : (-1:ℝ)^B.card ≠ 0) (add_left_cancel e)

theorem fit (U : Finset α) (P : Finset α → ℝ) (w : Finset α → Finset α → ℝ)
    (t : ℝ) (scale : P U * (2^U.card-1) * t = 1)
    (empty : ∀ M ⊆ U, w M ∅ = 0)
    (whole : ∀ B ⊆ U, B ≠ ∅ → w U B = -(-1:ℝ)^B.card*t)
    (off : ∀ M ⊂ U, ∀ R ⊂ M, w M R = 0)
    (diag : ∀ M ⊂ U, M ≠ ∅ →
      P M * ((-1:ℝ)^M.card * w M M) = -1 + P U * (2^M.card-1) * t)
    (B : Finset α) (sub : B ⊆ U) : response U P w B = target 1 B := by
  refine inject U _ _ ?_ B sub
  intro S hs
  rcases S.eq_empty_or_nonempty with e|ne
  · subst S
    simp only [alt, powerset_empty, sum_singleton, card_empty, pow_zero,
      one_mul, target, ↓reduceIte, response]
    apply sum_eq_zero
    intro M hm
    rw [empty_inter, empty M (mem_powerset.mp hm), mul_zero]
  rw [maskAlt, targetAlt S ne, ← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl U))]
  have a : alt S (w U) = -(2^S.card-1)*t :=
    budgetSharp S t _ (empty U (Subset.refl _)) (fun R hr => whole R (hr.trans hs))
  rw [ite_eq_left hs, a]
  have z (M : Finset α) (hm : M ∈ U.powerset.erase U) (neq : M ≠ S) :
      (if S ⊆ M then P M * alt S (w M) else 0) = 0 := by
    obtain ⟨nu, mu⟩ := mem_erase.mp hm
    split
    next sm =>
      have ss := Finset.ssubset_iff_subset_ne.mpr ⟨sm, Ne.symm neq⟩
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro R hr
      rw [off M (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp mu, nu⟩) R
        (lt_of_le_of_lt (mem_powerset.mp hr) ss), mul_zero]
    rfl
  by_cases su : S = U
  · subst S
    rw [sum_eq_zero fun M hm => z M hm (mem_erase.mp hm).1]
    linarith
  have ss := Finset.ssubset_iff_subset_ne.mpr ⟨hs, su⟩
  rw [sum_eq_single_of_mem S (mem_erase.mpr ⟨su, mem_powerset.mpr hs⟩) z,
    ite_eq_left (Subset.refl _)]
  have d : alt S (w S) = (-1:ℝ)^S.card*w S S := by
    unfold alt
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl S))]
    intro R hr nr
    rw [off S ss R (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hr,nr⟩), mul_zero]
  rw [d, diag S ss ne.ne_empty]
  ring

end MaskSTAR
