module

public import ExtraTaxon.ModelDefs

@[expose] public section

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {X S : Type} [Fintype X]

/-- `lem:special` The general law specializes to the table on the extra leaf. -/
theorem law_specializes {k : ℕ} (π : State k → ℝ) : law (X := Leaf k) π = cluster π := by
  rfl

theorem law_vanish (π : S → ℝ) (P : Setoid X) (χ : X → S) (h : ¬ P ≤ Setoid.ker χ) :
    law π P χ = 0 := by
  simp [law,h]

theorem law_coloring (π : S → ℝ) (P : Setoid X) (f : Quotient P → S) :
    law π P (f ∘ Quotient.mk P) = ∏ B : Quotient P, π (f B) := by
  have h : P ≤ Setoid.ker (f ∘ Quotient.mk P) := fun _ _ he => congrArg f (Quotient.sound he)
  rw [law,dite_eq_left h]
  apply Finset.prod_congr rfl
  intro B _
  exact Quotient.inductionOn B (fun _ => rfl)

variable [Fintype S]

theorem sum_colorings (P : Setoid X) (f : (X → S) → ℝ)
    (hs : ∀ χ, ¬ P ≤ Setoid.ker χ → f χ = 0) :
    ∑ χ, f χ = ∑ t : Quotient P → S, f (t ∘ Quotient.mk P) := by
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => t ∘ Quotient.mk P)
  · exact fun _ _ _ => Finset.mem_univ _
  · intro t _ _ u _ _ he
    funext B
    exact Quotient.inductionOn B (fun x => congrFun he x)
  · intro χ _ hn
    have h : P ≤ Setoid.ker χ := by
      by_contra he
      exact hn (hs χ he)
    let t : Quotient P → S := Quotient.lift χ (fun _ _ hxy => h hxy)
    exact ⟨t,Finset.mem_univ _,hn,rfl⟩
  · intros; rfl

/-- `lem:weights` A partition law has unit mass for normalized weights. -/
theorem law_total (π : S → ℝ) (hs : ∑ s, π s = 1) (P : Setoid X) :
    ∑ χ, law π P χ = 1 := by
  rw [sum_colorings P _ (law_vanish π P)]
  simp only [law_coloring]
  rw [← Fintype.prod_sum (fun (_ : Quotient P) s => π s)]
  simp [hs]

omit [Fintype S] in
theorem law_group (π : S → ℝ) (P R : Setoid X) (h : P ≤ R) (t : Quotient R → S) :
    law π P (t ∘ Quotient.mk R) =
      ∏ B : Quotient R, π (t B) ^ multiplicity h B := by
  change law π P ((t ∘ coarsen h) ∘ Quotient.mk P) = _
  rw [law_coloring,← Finset.prod_fiberwise Finset.univ (coarsen h)]
  refine Finset.prod_congr rfl ?_
  intro B _
  unfold multiplicity
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl ?_
  intro A ha
  simp only [Function.comp_apply,(Finset.mem_filter.mp ha).2]

/-- `lem:gram` The column Gram matrix factors over blocks of the join. -/
theorem joint_gram_eq (π : S → ℝ) (P Q : Setoid X) :
    (∑ χ, law π P χ * law π Q χ) = jointGram π P Q := by
  have hz (χ : X → S) (h : ¬ P ⊔ Q ≤ Setoid.ker χ) : law π P χ * law π Q χ = 0 := by
    by_cases ha : P ≤ Setoid.ker χ
    · rw [law_vanish π Q χ (fun hq => h (sup_le ha hq)), mul_zero]
    · rw [law_vanish π P χ ha,zero_mul]
  rw [sum_colorings (P ⊔ Q) _ hz]
  unfold jointGram powerSum
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [law_group π P _ le_sup_left,law_group π Q _ le_sup_right,← Finset.prod_mul_distrib]
  simp only [pow_add]

end ExtraTaxon
