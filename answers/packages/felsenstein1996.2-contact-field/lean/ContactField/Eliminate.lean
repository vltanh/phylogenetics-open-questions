module

public import ContactField.Defs

public section

open scoped BigOperators

namespace ContactField

noncomputable section

variable {V H : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem product_congr {factors : List (Factor V H)} {x y : V → H}
    (h : ∀ f ∈ factors, f.value x = f.value y) :
    factorProduct factors x = factorProduct factors y := by
  unfold factorProduct
  congr 1
  apply List.map_congr_left
  exact h

private theorem product_filter (i : V) (factors : List (Factor V H)) (z : V → H) :
    factorProduct (bucket i factors) z *
      factorProduct (factors.filter (fun f => decide (i ∉ f.scope))) z =
      factorProduct factors z := by
  induction factors with
  | nil => simp [factorProduct, bucket]
  | cons f fs ih =>
    simp only [bucket, factorProduct, decide_not] at ih ⊢
    by_cases hi : i ∈ f.scope
    · simp [hi, mul_assoc, ih]
    · simp [hi, mul_left_comm, ih]

private theorem scope_subset_fold (fs : List (Factor V H)) (s : Finset V) :
    s ⊆ fs.foldl (fun scope f => scope ∪ f.scope) s ∧
      ∀ f ∈ fs, f.scope ⊆ fs.foldl (fun scope f => scope ∪ f.scope) s := by
  induction fs generalizing s with
  | nil => simp
  | cons f fs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hU, hF⟩ := ih (s ∪ f.scope)
    refine ⟨Finset.Subset.trans (Finset.subset_union_left) hU, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Finset.Subset.trans (Finset.subset_union_right) hU
    · exact hF g hg

private theorem replacement_respects [Fintype H] (i : V) (factors : List (Factor V H))
    (scopes : ∀ f ∈ factors, f.respectsScope) :
    (replacement i factors).respectsScope := by
  intro x y agree
  change (∑ a : H, factorProduct (bucket i factors) (Function.update x i a)) = _
  unfold replacement
  apply Finset.sum_congr rfl
  intro a _
  apply product_congr
  intro f hf
  apply scopes f (List.mem_filter.mp hf).1
  intro j hj
  by_cases he : j = i
  · subst j
    simp
  · have hu := (scope_subset_fold (bucket i factors) {i}).2 f hf hj
    simp only [Function.update_of_ne he]
    exact agree j (Finset.mem_erase.mpr ⟨he, hu⟩)

private theorem eliminate_respects [Fintype H] (i : V) (factors : List (Factor V H))
    (scopes : ∀ f ∈ factors, f.respectsScope) :
    ∀ f ∈ eliminate i factors, f.respectsScope := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact replacement_respects i factors scopes
  · exact scopes f (List.mem_filter.mp hf).1

theorem eliminate_step [Fintype H] (i : V) (factors : List (Factor V H))
    (scopes : ∀ f ∈ factors, f.respectsScope) (z : V → H) :
    factorProduct (eliminate i factors) z =
      ∑ a : H, factorProduct factors (Function.update z i a) := by
  let outside := factors.filter (fun f => decide (i ∉ f.scope))
  have fixed (a : H) : factorProduct outside z =
      factorProduct outside (Function.update z i a) := by
    apply product_congr
    intro f hf
    have hm := List.mem_filter.mp hf
    apply scopes f hm.1
    intro j hj
    have hn : i ∉ f.scope := of_decide_eq_true hm.2
    have he : j ≠ i := fun hij => hn (hij ▸ hj)
    simp [Function.update_of_ne he]
  change (∑ a : H, factorProduct (bucket i factors) (Function.update z i a)) *
    factorProduct outside z = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [fixed a]
  exact product_filter i factors _

private abbrev Completion (s : Finset V) (z : V → H) :=
  {a : V → H // ∀ j ∉ s, a j = z j}

private def fillOne (s : Finset V) (z : V → H) (i : V) (hi : i ∉ s) :
    Completion s z × H ≃ Completion (insert i s) z where
  toFun x := ⟨Function.update x.1.val i x.2, by
    intro j hj
    have hn : j ≠ i := fun he => hj (he ▸ Finset.mem_insert_self _ _)
    rw [Function.update_of_ne hn]
    exact x.1.property j (fun hs => hj (Finset.mem_insert_of_mem hs))⟩
  invFun x := (⟨Function.update x.val i (z i), by
    intro j hj
    by_cases he : j = i
    · subst j
      simp
    · rw [Function.update_of_ne he]
      exact x.property j (by simpa [he])⟩, x.val i)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext j
      by_cases hj : j = i
      · subst j
        simpa using (x.1.property i hi).symm
      · simp [Function.update_of_ne hj]
    · simp
  right_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]

private def sliceSum [Fintype V] [Fintype H] (s : Finset V) (z : V → H)
    (f : (V → H) → ℝ) : ℝ := by
  classical
  exact ∑ a : Completion s z, f a.val

private theorem sliceSum_empty [Fintype V] [Fintype H] (z : V → H)
    (f : (V → H) → ℝ) : sliceSum ∅ z f = f z := by
  classical
  unfold sliceSum
  let a : Completion ∅ z := ⟨z, fun _ _ => rfl⟩
  have same (x : Completion ∅ z) : x = a := by
    apply Subtype.ext
    funext j
    exact x.property j (by simp)
  rw [Finset.sum_eq_single a]
  · intro x _ h
    exact (h (same x)).elim
  · simp

private theorem sliceSum_all [Fintype V] [Fintype H] (z : V → H)
    (f : (V → H) → ℝ) : sliceSum Finset.univ z f = ∑ a : V → H, f a := by
  classical
  unfold sliceSum
  let e : Completion Finset.univ z ≃ (V → H) :=
    ⟨Subtype.val, fun a => ⟨a, by simp⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem sliceSum_insert [Fintype V] [Fintype H] (s : Finset V) (z : V → H)
    (i : V) (hi : i ∉ s) (f : (V → H) → ℝ) :
    sliceSum s z (fun a => ∑ h : H, f (Function.update a i h)) =
      sliceSum (insert i s) z f := by
  classical
  unfold sliceSum
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (fillOne s z i hi) _ _ fun _ => rfl

private theorem finish_slice [Fintype V] [Fintype H] (order : List V)
    (factors : List (Factor V H)) (nodup : order.Nodup)
    (scopes : ∀ f ∈ factors, f.respectsScope) (anchor : V → H) :
    factorProduct (finish order factors) anchor =
      sliceSum order.toFinset anchor (factorProduct factors) := by
  induction order generalizing factors with
  | nil => simp [finish, sliceSum_empty]
  | cons i rest ih =>
    have hn := List.nodup_cons.mp nodup
    change factorProduct (finish rest (eliminate i factors)) anchor = _
    rw [ih _ hn.2 (eliminate_respects i factors scopes)]
    simp_rw [show factorProduct (eliminate i factors) =
      (fun a => ∑ h : H, factorProduct factors (Function.update a i h)) by
      funext a
      exact eliminate_step i factors scopes a]
    rw [List.toFinset_cons, ← sliceSum_insert _ _ _ (by simpa using hn.1)]

private theorem finish_length [Fintype H] (order : List V) (factors : List (Factor V H)) :
    (finish order factors).length ≤ factors.length + order.length := by
  induction order generalizing factors with
  | nil => simp [finish]
  | cons i rest ih =>
    have hlen := List.length_filter_le (p := fun f : Factor V H => decide (i ∉ f.scope)) factors
    have hrec := ih (eliminate i factors)
    change (finish rest (eliminate i factors)).length ≤ _
    change (finish rest (eliminate i factors)).length ≤
      (factors.filter (fun f => decide (i ∉ f.scope))).length + 1 + rest.length at hrec
    simp only [List.length_cons]
    omega

theorem exact_elimination {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
    (factors : List (Factor V H)) (order : List V)
    (complete : completeOrder order)
    (scopes : ∀ f ∈ factors, f.respectsScope) (anchor : V → H) :
    factorProduct (finish order factors) anchor = partition factors ∧
    (finish order factors).length ≤ factors.length + order.length := by
  refine ⟨?_, finish_length order factors⟩
  rw [finish_slice order factors complete.1 scopes, complete.2, sliceSum_all]
  rfl

end

end ContactField
