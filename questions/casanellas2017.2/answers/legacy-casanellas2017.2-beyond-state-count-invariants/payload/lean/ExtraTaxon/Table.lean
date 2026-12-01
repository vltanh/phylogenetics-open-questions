import ExtraTaxon.Defs

noncomputable section
open scoped BigOperators Classical

namespace ExtraTaxon

variable {k : ℕ}

theorem cluster_zero_of_not_refines (π : State k → ℝ) (P : Partition k)
    (χ : Pattern k) (h : ¬ P ≤ Setoid.ker χ) : cluster π P χ = 0 := by
  classical
  simp [cluster, h]

theorem cluster_pos (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (P : Partition k) (χ : Pattern k) (h : P ≤ Setoid.ker χ) :
    0 < cluster π P χ := by
  classical
  rw [cluster, dif_pos h]
  exact Finset.prod_pos fun _ _ => hπ _

theorem cluster_bot (π : State k → ℝ) (χ : Pattern k) :
    cluster π ⊥ χ = ∏ x, π (χ x) := by
  classical
  rw [cluster, dif_pos bot_le]
  calc
    _ = ∏ B : Quotient (⊥ : Partition k),
        π (χ (Setoid.quotientBotEquiv B)) := by
      apply Finset.prod_congr rfl
      intro B _
      refine Quotient.inductionOn B ?_
      intro x
      rfl
    _ = ∏ x, π (χ x) :=
      Setoid.quotientBotEquiv.prod_comp (fun x => π (χ x))

theorem cluster_kernel_of_surjective (π : State k → ℝ) (χ : Pattern k)
    (hχ : Function.Surjective χ) :
    cluster π (Setoid.ker χ) χ = ∏ s, π s := by
  classical
  rw [cluster, dif_pos le_rfl]
  exact (Setoid.quotientKerEquivOfSurjective χ hχ).prod_comp π

theorem block_label_exists (P : Partition k) (hP : P ≠ ⊥) :
    Nonempty (Quotient P ↪ State k) := by
  classical
  have hsurj : Function.Surjective (Quotient.mk P) :=
    fun B => ⟨B.out, B.out_eq⟩
  have hninj : ¬ Function.Injective (Quotient.mk P) := by
    intro hi
    apply hP
    apply le_antisymm _ bot_le
    intro x y hxy
    exact hi (Quotient.sound hxy)
  have hc := Fintype.card_lt_of_surjective_not_injective
    (Quotient.mk P) hsurj hninj
  have hbound : Fintype.card (Quotient P) ≤ Fintype.card (State k) := by
    simpa only [Fintype.card_option, Nat.lt_add_one_iff] using hc
  exact Function.Embedding.nonempty_of_card_le hbound

theorem representative_kernel (P : Partition k) (hP : P ≠ ⊥) :
    Setoid.ker (representative P) = P := by
  classical
  have he := block_label_exists P hP
  rw [representative, dif_pos he]
  apply Setoid.ext
  intro x y
  change he.some (Quotient.mk P x) = he.some (Quotient.mk P y) ↔ P x y
  rw [he.some.injective.eq_iff, Quotient.eq]

theorem pair_ne_bot (a : State k) : pairPartition a ≠ ⊥ := by
  intro h
  have hrel : pairPartition a none (some a) := rfl
  rw [h] at hrel
  cases hrel

/-- The only refinements of a partition with one doubleton and all other
blocks singleton are itself and the discrete partition. -/
theorem below_pair (P : Partition k) (a : State k)
    (h : P ≤ pairPartition a) : P = ⊥ ∨ P = pairPartition a := by
  by_cases hpair : P none (some a)
  · right
    apply le_antisymm h
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact P.refl' _
      | some j =>
        have hj : a = j := hxy
        subst j
        exact hpair
    | some i =>
      cases y with
      | none =>
        have hi : i = a := hxy
        subst i
        exact P.symm' hpair
      | some j =>
        have hij : i = j := hxy
        subst j
        exact P.refl' _
  · left
    apply le_antisymm _ bot_le
    intro x y hxy
    have he := h hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        have hj : a = j := he
        subst j
        exact (hpair hxy).elim
    | some i =>
      cases y with
      | none =>
        have hi : i = a := he
        subst i
        exact (hpair (P.symm' hxy)).elim
      | some j =>
        have hij : i = j := he
        exact congrArg some hij

theorem relabelled_kernel (a b : State k) :
    Setoid.ker (relabelled a b) = pairPartition a := by
  classical
  apply Setoid.ext
  intro x y
  exact (Equiv.swap a b).injective.eq_iff

theorem duplicate_surjective (a : State k) :
    Function.Surjective (duplicate a) :=
  fun s => ⟨some s, rfl⟩

theorem relabelled_surjective (a b : State k) :
    Function.Surjective (relabelled a b) :=
  (Equiv.swap a b).surjective.comp (duplicate_surjective a)

theorem cluster_bot_duplicate (π : State k → ℝ) (a : State k) :
    cluster π ⊥ (duplicate a) = π a * ∏ s, π s := by
  classical
  rw [cluster_bot, Fintype.prod_option]
  rfl

theorem cluster_bot_relabelled (π : State k → ℝ) (a b : State k) :
    cluster π ⊥ (relabelled a b) = π b * ∏ s, π s := by
  classical
  rw [cluster_bot, Fintype.prod_option]
  simp only [relabelled, Function.comp_apply, duplicate,
    Option.getD_none, Option.getD_some, Equiv.swap_apply_left]
  rw [Equiv.prod_comp (Equiv.swap a b) π]

theorem assemble_at_pair (π : State k → ℝ) (c : Coefficients k)
    (a : State k) (χ : Pattern k) (hχ : Setoid.ker χ = pairPartition a) :
    assemble π c χ = c ⊥ * cluster π ⊥ χ +
      c (pairPartition a) * cluster π (pairPartition a) χ := by
  classical
  apply Fintype.sum_eq_add _ _ (Ne.symm (pair_ne_bot a))
  intro P hP
  have hn : ¬ P ≤ Setoid.ker χ := by
    intro hp
    rw [hχ] at hp
    rcases below_pair P a hp with h0 | h1
    · exact hP.1 h0
    · exact hP.2 h1
  rw [cluster_zero_of_not_refines π P χ hn, mul_zero]

/-- The extra character contrast isolates precisely the discrete-partition
coefficient.  No generic-frequency assumption is used. -/
theorem contrast_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    contrast π a b (assemble π c) = c ⊥ := by
  classical
  have hprod : (∏ s, π s) ≠ 0 := ne_of_gt (Finset.prod_pos fun s _ => hπ s)
  have hdiff : π a - π b ≠ 0 := sub_ne_zero.mpr hab
  have hd := assemble_at_pair π c a (duplicate a) rfl
  have hr := assemble_at_pair π c a (relabelled a b) (relabelled_kernel a b)
  have hqd : cluster π (pairPartition a) (duplicate a) = ∏ s, π s :=
    cluster_kernel_of_surjective π _ (duplicate_surjective a)
  have hqr : cluster π (pairPartition a) (relabelled a b) = ∏ s, π s := by
    rw [← relabelled_kernel a b]
    exact cluster_kernel_of_surjective π _ (relabelled_surjective a b)
  rw [contrast, hd, hr, cluster_bot_duplicate, cluster_bot_relabelled, hqd, hqr]
  field_simp [hdiff, hprod]
  <;> ring

/-- Triangular evaluation is proved from the actual compatibility condition in
the probability table. -/
theorem triangular_evaluation (π : State k → ℝ) (c : Coefficients k)
    (P : Partition k) (hP : P ≠ ⊥) :
    assemble π c (representative P) =
      c P * cluster π P (representative P) +
        ∑ Q : {Q : Partition k // Q < P},
          c Q.val * cluster π Q.val (representative P) := by
  classical
  have hker := representative_kernel P hP
  have hsplit : assemble π c (representative P) =
      (∑ Q, if Q = P then c P * cluster π P (representative P) else 0) +
      ∑ Q, if Q < P then c Q * cluster π Q (representative P) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    by_cases heq : Q = P
    · subst Q
      simp
    · by_cases hlt : Q < P
      · simp [heq, hlt]
      · have hn : ¬ Q ≤ Setoid.ker (representative P) := by
          rw [hker]
          exact fun hle => hlt (lt_of_le_of_ne hle heq)
        simp [heq, hlt, cluster_zero_of_not_refines π Q _ hn]
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun Q : Partition k => Q < P))
    (fun Q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _

end ExtraTaxon
