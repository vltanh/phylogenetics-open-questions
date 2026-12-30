module

public import ReticulationMoments.Rank

set_option autoImplicit false

@[expose] public section

namespace ReticulationMoments.Proof

open MeasureTheory Finset

noncomputable section

variable {R I : Type} {X : I → Type}

open Polynomial
open scoped Classical

variable [Fintype R] {n : R → ℕ}

abbrev Choice (n : R → ℕ) := (r : R) → Fin (n r)

def exponent (j : Choice n) (r : R) := (j r).val

def grid (node : (r : R) → Fin (n r) → Probability) (j : Choice n) : Point R :=
  fun r => node r (j r)

def joint (w : (r : R) → Fin (n r) → ℝ) (j : Choice n) := ∏ r, w r (j r)

variable [DecidableEq R]

lemma column_zero (node : (r : R) → Fin (n r) → Probability)
    (pos : ∀ r, 0 < n r) (inj : ∀ r, Function.Injective (node r))
    (c : Choice n → ℝ) (g : Point R) (r : R)
    (z : ∀ i, series exponent c (Function.update g r (node r i)) = 0) :
    series exponent c g = 0 := by
  let coeff := fun j : Choice n => c j * ∏ s ∈ univ.erase r, (g s:ℝ)^(exponent j s)
  let p : ℝ[X] := ∑ j : Choice n, monomial (exponent j r) (coeff j)
  have ev (t : Probability) :
      p.eval (t:ℝ) = series exponent c (Function.update g r t) := by
    simp only [p,eval_finsetSum,eval_monomial,series,monoTerm]
    apply sum_congr rfl
    intro j _
    rw [← prod_erase_mul _ _ (mem_univ r),Function.update_self]
    unfold coeff
    rw [mul_assoc]
    congr 2
    exact prod_congr rfl fun s hs => by rw [Function.update_of_ne (mem_erase.mp hs).1]
  have deg : p.natDegree ≤ n r - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans ?_
    exact Nat.le_sub_one_of_lt (j r).isLt
  have zero := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (Subtype.val_injective.comp (inj r)) (fun i => (ev (node r i)).trans (z i))
    (by rw [Fintype.card_fin]; have := pos r; omega)
  have ht := ev (g r)
  rwa [zero,eval_zero,Function.update_eq_self,eq_comm] at ht

lemma grid_zero (node : (r : R) → Fin (n r) → Probability)
    (pos : ∀ r, 0 < n r) (inj : ∀ r, Function.Injective (node r))
    (c : Choice n → ℝ) (z : ∀ j, series exponent c (grid node j) = 0) :
    ∀ g, series exponent c g = 0 := by
  have aux (s : Finset R) (g : Point R)
      (hg : ∀ r, r ∉ s → ∃ j, g r = node r j) : series exponent c g = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      choose j hj using fun r => hg r (notMem_empty _)
      exact (congrArg (series exponent c) (funext hj)).trans (z j)
    | @insert r s hr ih =>
      refine column_zero node pos inj c g r (fun i => ih _ ?_)
      intro t ht
      by_cases tr : t = r
      · subst t
        exact ⟨i,Function.update_self _ _ _⟩
      rw [Function.update_of_ne tr]
      exact hg _ (by simp [tr,ht])
  intro g
  exact aux univ g (fun r h => False.elim (h (mem_univ _)))

lemma grid_pd (node : (r : R) → Fin (n r) → Probability)
    (pos : ∀ r, 0 < n r) (inj : ∀ r, Function.Injective (node r))
    (w : (r : R) → Fin (n r) → ℝ) (p : ∀ r i, 0 < w r i)
    (c : Choice n → ℝ) (nz : ∃ g, series exponent c g ≠ 0) :
    0 < evalAt (grid node) (joint w) (fun g => series exponent c g * series exponent c g) := by
  have hit : ∃ j, series exponent c (grid node j) ≠ 0 := by
    by_contra! h
    obtain ⟨g,hg⟩ := nz
    exact hg (grid_zero node pos inj c h g)
  have pw (j) : 0 < joint w j := prod_pos fun r _ => p r _
  obtain ⟨j,hj⟩ := hit
  exact sum_pos' (fun i _ => mul_nonneg (pw i).le (mul_self_nonneg _))
    ⟨j,mem_univ j,mul_pos (pw j) (mul_self_pos.mpr hj)⟩

end

end ReticulationMoments.Proof
