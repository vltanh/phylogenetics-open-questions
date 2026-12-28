import TKFConvergence.Model

namespace TKFConvergence

open scoped BigOperators

theorem replicated_card {d : ℕ} (f : Fin d → ℕ) :
    (∑ i, Multiset.replicate (f i) (some i)).card = ∑ i, f i := by
  classical
  have h : ∀ s : Finset (Fin d),
      (∑ i ∈ s, Multiset.replicate (f i) (some i)).card = ∑ i ∈ s, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  exact h Finset.univ

theorem replicated_count {d : ℕ} (f : Fin d → ℕ) (i : Fin d) :
    (∑ j, Multiset.replicate (f j) (some j)).count (some i) = f i := by
  classical
  have h : ∀ s : Finset (Fin d),
      (∑ j ∈ s, Multiset.replicate (f j) (some j)).count (some i) =
        ∑ j ∈ s, if j = i then f j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        by_cases h : a = i
        · subst a
          simp [ha, ih, Multiset.count_replicate]
        · simp [ha, ih, h, Ne.symm h, Multiset.count_replicate]
  simpa using h Finset.univ

theorem budgetMultiset_card {d s : ℕ} (f : BoundedFeature d s)
    (hf : (∑ i, (f i).val) ≤ s) : (budgetMultiset f).card = s := by
  rw [budgetMultiset, Multiset.card_add, replicated_card, Multiset.card_replicate]
  omega

theorem budgetMultiset_count {d s : ℕ} (f : BoundedFeature d s) (i : Fin d) :
    (budgetMultiset f).count (some i) = (f i).val := by
  simp [budgetMultiset, replicated_count, Multiset.count_replicate]

/-- The elementary stars-and-bars bound includes all tied interior features. -/
theorem budget_card_bound (d s : ℕ) :
    Fintype.card (BudgetFeature d s) ≤ (s + d).choose d := by
  classical
  let enc : BudgetFeature d s → Sym (Option (Fin d)) s :=
    fun f => ⟨budgetMultiset f.val, budgetMultiset_card f.val f.property⟩
  have hi : Function.Injective enc := by
    intro f g hfg
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hc := congrArg
      (fun q : Sym (Option (Fin d)) s => q.val.count (some i)) hfg
    simpa [enc, budgetMultiset_count] using hc
  calc
    Fintype.card (BudgetFeature d s) ≤ Fintype.card (Sym (Option (Fin d)) s) :=
      Fintype.card_le_of_injective enc hi
    _ = (s + d).choose d := by
      rw [Sym.card_sym_eq_choose]
      simp only [Fintype.card_option, Fintype.card_fin]
      have he : d + 1 + s - 1 = s + d := by omega
      rw [he]
      exact Nat.choose_symm_add

theorem realized_budget (x y : List Letter) (f : RealizedFeature x y) :
    (∑ i, (f.val i).val) ≤ min x.length y.length := by
  rcases f.property with ⟨h, hh, hf⟩
  have hb := history_feature_budget h
  simpa [featureMass, hf, natFeature, hh.1, hh.2] using hb

theorem realized_card_bound (x y : List Letter) :
    Fintype.card (RealizedFeature x y) ≤
      (min x.length y.length + 6).choose 6 := by
  classical
  let enc : RealizedFeature x y → BudgetFeature 6 (min x.length y.length) :=
    fun f => ⟨f.val, realized_budget x y f⟩
  have hi : Function.Injective enc := by
    intro f g hfg
    exact Subtype.ext (congrArg (fun q : BudgetFeature 6 (min x.length y.length) => q.val) hfg)
  exact (Fintype.card_le_of_injective enc hi).trans
    (budget_card_bound 6 (min x.length y.length))

theorem realized_jc_budget (x y : List Letter) (f : RealizedJcFeature x y) :
    (∑ i, (f.val i).val) ≤ min x.length y.length := by
  rcases f.property with ⟨h, hh, hf⟩
  have hb := jc_feature_budget h
  simpa [hf, natFeature, hh.1, hh.2] using hb

theorem realized_jc_card_bound (x y : List Letter) :
    Fintype.card (RealizedJcFeature x y) ≤
      (min x.length y.length + 3).choose 3 := by
  classical
  let enc : RealizedJcFeature x y → BudgetFeature 3 (min x.length y.length) :=
    fun f => ⟨f.val, realized_jc_budget x y f⟩
  have hi : Function.Injective enc := by
    intro f g hfg
    exact Subtype.ext (congrArg (fun q : BudgetFeature 3 (min x.length y.length) => q.val) hfg)
  exact (Fintype.card_le_of_injective enc hi).trans
    (budget_card_bound 3 (min x.length y.length))

theorem history_has_realized_feature {x y : List Letter} (h : History)
    (hh : Fits x y h) :
    ∃ f : RealizedFeature x y, natFeature f.val = h.feature := by
  let v : BoundedFeature 6 (min x.length y.length) := fun i =>
    ⟨h.feature i, by
      have hi := feature_coordinate_le h i
      rw [hh.1, hh.2] at hi
      omega⟩
  exact ⟨⟨v, ⟨h, hh, rfl⟩⟩, rfl⟩

theorem history_has_realized_jc_feature {x y : List Letter} (h : History)
    (hh : Fits x y h) :
    ∃ f : RealizedJcFeature x y, natFeature f.val = JcFeature h := by
  let v : BoundedFeature 3 (min x.length y.length) := fun i =>
    ⟨JcFeature h i, by
      have hi : JcFeature h i ≤ ∑ j, JcFeature h j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (JcFeature h j)) (Finset.mem_univ i)
      have hb := jc_feature_budget h
      rw [hh.1, hh.2] at hb
      omega⟩
  exact ⟨⟨v, ⟨h, hh, rfl⟩⟩, rfl⟩

end TKFConvergence
