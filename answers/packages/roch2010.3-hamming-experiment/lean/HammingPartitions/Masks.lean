module

public import HammingPartitions.TreeModel

@[expose] public noncomputable section

namespace HammingPartitions

variable {m n e k r : ℕ}

private theorem mask_law (u : Fin e → ℝ) (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    law (maskMass u) := by
  constructor
  · intro b
    apply Finset.prod_nonneg
    intro a _
    split
    · exact (hu a).1
    · exact sub_nonneg.mpr (hu a).2
  · unfold maskMass
    rw [← Fintype.prod_sum (κ := fun _ : Fin e => Bool)
      (fun a b => if b then u a else 1 - u a)]
    simp

private theorem mask_pair (u : Fin e → ℝ) (a : Fin e) (b c : Mask e)
    (hb : b a = true) (hc : c a = false) (h : ∀ j, j ≠ a → b j = c j) :
    maskMass u c = (1 - u a) * (maskMass u b + maskMass u c) := by
  let w (x : Mask e) (j : Fin e) := if x j then u j else 1 - u j
  have hw : (∏ j ∈ Finset.univ.erase a, w b j) = ∏ j ∈ Finset.univ.erase a, w c j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [w, h j (Finset.ne_of_mem_erase hj)]
  have hmass (x : Mask e) : maskMass u x = w x a * ∏ j ∈ Finset.univ.erase a, w x j :=
    (Finset.mul_prod_erase Finset.univ (w x) (Finset.mem_univ a)).symm
  rw [hmass b, hmass c, hw, ← add_mul]
  have hon : w b a + w c a = 1 := by simp [w, hb, hc]
  rw [hon, one_mul]
  simp only [w, hc, Bool.false_eq_true, ite_false]

/-- Summing over a free bit gives its Bernoulli factor for the event that it is clear. -/
private theorem mask_one (u : Fin e → ℝ) (a : Fin e) (f : Mask e → ℝ)
    (hf : ∀ b c : Mask e, (∀ j, j ≠ a → b j = c j) → f b = f c) :
    (∑ b, if b a = false then maskMass u b * f b else 0) =
      (1 - u a) * (∑ b, maskMass u b * f b) := by
  let E := (Equiv.piSplitAt a (fun _ => Bool)).symm
  rw [← E.sum_comp (fun b => if b a = false then maskMass u b * f b else 0),
    ← E.sum_comp (fun b => maskMass u b * f b),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hb : E (true, d) a = true := by simp [E, Equiv.piSplitAt_symm_apply]
  have hc : E (false, d) a = false := by simp [E, Equiv.piSplitAt_symm_apply]
  have heq : ∀ j, j ≠ a → E (true, d) j = E (false, d) j := by
    intro j hj
    simp only [E, Equiv.piSplitAt_symm_apply, dite_eq_right hj]
  rw [Fintype.sum_bool, Fintype.sum_bool, ite_eq_right (by simp [hb]),
    ite_eq_left hc, zero_add, hf _ _ heq, ← add_mul, ← mul_assoc,
    ← mask_pair u a _ _ hb hc heq]

/-- Independent marks and functions of the complementary edges. Paper `lem:tree`. -/
theorem mask_independence (u : Fin e → ℝ) (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) :
    law (maskMass u) ∧
    ∀ (S : Finset (Fin e)) (f : Mask e → ℝ),
      (∀ b c : Mask e, (∀ a ∉ S, b a = c a) → f b = f c) →
      (∑ b, if (∀ a ∈ S, b a = false) then maskMass u b * f b else 0) =
        (∏ a ∈ S, (1 - u a)) * (∑ b, maskMass u b * f b) := by
  refine ⟨mask_law u hu, ?_⟩
  intro S f
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro hf
    have hS : ∀ b c : Mask e, (∀ j ∉ S, b j = c j) → f b = f c := by
      intro b c h
      exact hf b c fun j hj => h j (fun hj' => hj (Finset.mem_insert_of_mem hj'))
    let g (b : Mask e) := if ∀ j ∈ S, b j = false then f b else 0
    have hg : ∀ b c : Mask e, (∀ j, j ≠ a → b j = c j) → g b = g c := by
      intro b c h
      have heq : (∀ j ∈ S, b j = false) ↔ ∀ j ∈ S, c j = false := by
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        rw [h j (by rintro rfl; exact ha hj)]
      have he := hf b c fun j hj => h j (fun he' => hj (Finset.mem_insert.mpr (.inl he')))
      simp only [g, heq, he]
    rw [Finset.prod_insert ha, mul_assoc, ← ih hS]
    simpa only [g, Finset.forall_mem_insert, ite_and, mul_ite, mul_zero] using mask_one u a g hg

end HammingPartitions
