module
public import CamusQuartetStop.Inference
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


theorem localBudget {A : Type*} [Fintype A] [DecidableEq A] (S : Finset (A × Bool)) :
    coverBudget univ separated (fun e : A × Bool => {e}) S =
      if separated S then (S.card : WithTop ℕ) else ⊤ := by
  let gain := fun e : A × Bool => ({e} : Finset (A × Bool))
  have ident (F : Finset (A × Bool)) : gainUnion gain F = F := by
    ext e
    simp [gainUnion,gain]
  have mem (F : Finset (A × Bool)) (h : covers gain F S) : S ⊆ F := by
    rw [covers,ident] at h
    exact h
  change coverBudget univ separated gain S = _
  split
  · rename_i hs
    refine le_antisymm ?_ (Finset.le_inf fun F hf => ?_)
    · have h : covers gain S S := by rw [covers,ident]
      exact inf_le (f := fun F : Finset (A × Bool) => (F.card : WithTop ℕ))
        (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs,h⟩)
    · exact WithTop.coe_le_coe.mpr (card_le_card (mem F (mem_filter.mp hf).2.2))
  · rename_i hs
    refine top_unique (Finset.le_inf fun F hf => ?_)
    obtain ⟨_,hc,h⟩ := mem_filter.mp hf
    exact False.elim (hs (Set.InjOn.mono (coe_subset.mpr (mem F h)) hc))

theorem allSites {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (success : Ω → Prop)
    [DecidablePred success] (m : ℕ) :
    (∑ x : Fin m → Ω, if ∀ a, success (x a) then productLaw m p x else 0) =
      (∑ i, if success i then p i else 0)^m := by
  let w (i : Ω) := if success i then p i else 0
  calc
    _ = ∑ x : Fin m → Ω, ∏ a, w (x a) := by
      apply sum_congr rfl
      intro x _
      split
      · rename_i h
        exact prod_congr rfl fun a _ => by simp [w,h a]
      · rename_i h
        push Not at h
        obtain ⟨a,ha⟩ := h
        exact (prod_eq_zero (mem_univ a) (by simp [w,ha])).symm
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin m => Ω) (fun _ => w)]
      simp [w]

theorem graftLaw (g : ℝ) (q : Resolution) :
    (1-g) * mscMass (Real.log (10/3)) 0 q + g * mscMass (Real.log (10/3)) 1 q =
      ![4/5 - 7*g/10, 1/10 + 7*g/10, 1/10] q := by
  fin_cases q <;> norm_num [mscMass,Real.exp_neg,Real.exp_log] <;> ring

end CamusQuartetStop
