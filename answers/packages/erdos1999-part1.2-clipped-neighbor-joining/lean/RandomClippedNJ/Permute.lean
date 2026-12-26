module
public import RandomClippedNJ.Bits
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

private lemma reindex_mean {I : Type} [Fintype I] (p p' : I → ℝ)
    (F : ℕ → ℝ) (e : Equiv.Perm I) (weights : ∀ k, p k = p' (e k)) :
    bitMean p (fun x => F (bitCount x)) = bitMean p' (fun x => F (bitCount x)) := by
  let E := e.arrowCongr (Equiv.refl Bool)
  have reindex (x : I → Bool) (k : I) : E x (e k) = x k := by
    simp [E, Equiv.arrowCongr_apply]
  unfold bitMean
  apply Fintype.sum_equiv E
  intro x
  refine congrArg₂ (· * ·) ?_ (congrArg F ?_)
  · unfold bitMass
    apply Fintype.prod_equiv e
    intro k
    rw [reindex, weights k]
  · unfold bitCount
    rw [card_filter, card_filter]
    apply Fintype.sum_equiv e
    intro k
    rw [reindex]

theorem bitSwap {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i j : I)
    (q : ℝ) (F : ℕ → ℝ) (he : p i = p j) :
    bitMean (Function.update p i q) (fun x => F (bitCount x)) =
      bitMean (Function.update p j q) (fun x => F (bitCount x)) := by
  let e := Equiv.swap i j
  have weights (k : I) : Function.update p i q k = Function.update p j q (e k) := by
    by_cases hi : k = i
    · simp [hi, e]
    by_cases hj : k = j
    · subst k
      simp [e, hi, Ne.symm hi, he]
    simp [e, Equiv.swap_apply_def, hi, hj]
  exact reindex_mean _ _ F e weights

theorem majorityEndpoint {I : Type} [Fintype I] [DecidableEq I] (z : I → Bool) (i : I) :
    Fintype.card I ≤ 2 * (univ.filter (fun j => z j = z i)).card ∨
    Fintype.card I ≤ 2 * (univ.filter (fun j => Function.update z i (!z i) j = (!z i))).card := by
  have sub : (univ.filter fun j => ¬z j = z i) ⊆
      univ.filter (fun j => Function.update z i (!z i) j = (!z i)) := by
    intro j hj
    obtain ⟨mem, hne⟩ := mem_filter.mp hj
    have hji : j ≠ i := fun h => hne (congrArg z h)
    exact mem_filter.mpr ⟨mem, (Function.update_of_ne hji _ _).trans (Bool.eq_not_of_ne hne)⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun j => z j = z i)
  rw [card_univ] at h
  have := card_le_card sub
  omega

end RandomClippedNJ
