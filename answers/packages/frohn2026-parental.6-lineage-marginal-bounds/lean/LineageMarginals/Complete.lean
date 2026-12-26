module

public import LineageMarginals.Down

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


variable {t : ℕ → Configuration} {w m loss : Table}

lemma complete_partial (hj : J.linkTree) (hu : UpPass J S w m)
    (A : Finset ℕ) (t : ℕ → Configuration) (ha : A ⊆ J.region.ids)
    (hs : ∀ i ∈ A, t i ∈ support S (J.region.set i))
    (hc : ∀ i ∈ A, i ≠ J.root →
      J.parent i ∈ A ∧ matched J i (t i) (t (J.parent i))) :
    ∃ u, Coherent J S u ∧ (∀ i ∈ A, u i = t i) ∧
      ∀ i ∈ J.region.ids, i ∉ A → residual J w m i (u i) = 0 := by
  let R (i : ℕ) (f : ℕ → Configuration) (x : Configuration) :=
    x ∈ support S (J.region.set i) ∧
    (i ∈ A → x = t i) ∧ (i ∉ A → residual J w m i x = 0) ∧
    (i ≠ J.root → i ∉ A → f (J.parent i) ∈ support S (J.region.set (J.parent i)) →
      matched J i x (f (J.parent i)))
  have pick (i : ℕ) (hi : i ∈ J.region.ids) (f : ℕ → Configuration) :
      ∃ x, R i f x := by
    by_cases hin : i ∈ A
    · exact ⟨t i,hs i hin,fun _ => rfl,by simp [hin],by simp [hin]⟩
    by_cases hp : f (J.parent i) ∈ support S (J.region.set (J.parent i))
    · obtain ⟨x,hx,he,hr⟩ := (hu _ hi).2 _ (project_support hp _)
      exact ⟨x,hx,by simp [hin],fun _ => hr,fun _ _ _ => he⟩
    obtain ⟨x,hx,_,hr⟩ := (hu _ hi).2 ∅ (support_iff.mpr (empty_subset _))
    exact ⟨x,hx,by simp [hin],fun _ => hr,by simp [hp]⟩
  have deps (i : ℕ) (hi : i ∈ J.region.ids) (f g : ℕ → Configuration) (x : Configuration)
      (h : ∀ j ∈ J.region.ids, J.depth j < J.depth i → f j = g j)
      (he : R i f x) : R i g x := by
    refine ⟨he.1,he.2.1,he.2.2.1,fun hr => ?_⟩
    have h' := mem_erase.mpr ⟨hr,hi⟩
    rw [← h _ (parent_id hj h') (deeper hj h')]
    exact he.2.2.2 hr
  obtain ⟨u,hu⟩ := solve_constraints J.region.ids J.depth R pick deps
  refine ⟨u,⟨fun i hi => (hu i hi).1,?_⟩,fun i hi => (hu i (ha hi)).2.1 hi,
    fun i hi => (hu i hi).2.2.1⟩
  intro i hi
  obtain ⟨hne,hi'⟩ := mem_erase.mp hi
  by_cases hin : i ∈ A
  · obtain ⟨hp,hc'⟩ := hc i hin hne
    rw [(hu i hi').2.1 hin,(hu _ (ha hp)).2.1 hp]
    exact hc'
  exact (hu _ hi').2.2.2 hne hin (hu _ (parent_id hj hi)).1

lemma up_minimum (hj : J.linkTree) (hu : UpPass J S w m) :
    ∃ u, Coherent J S u ∧ totalRows J w u = m J.root ∅ := by
  obtain ⟨u,hc,_,hz⟩ := complete_partial hj hu ∅ (fun _ => ∅)
    (empty_subset _) (by simp) (by simp)
  exact ⟨u,hc,by rw [total_residual hj hc,sum_eq_zero fun i hi => hz i hi (by simp),add_zero]⟩

lemma branch_bound (hj : J.linkTree) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (ht : Coherent J S t) (hi : i ∈ J.region.ids) :
    m J.root ∅ + loss i (t i) ≤ totalRows J w t := by
  rw [total_residual hj ht]
  apply add_le_add_right
  apply (loss_lower hj hu hd ht hi).trans
  have hne : i ∉ earlier J i := by simp [earlier]
  rw [add_comm,← sum_insert (f:=fun j => residual J w m j (t j)) hne]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hi (filter_subset _ _))
    (fun j h _ => (hu _ h).1 _ (ht.1 _ h))

end LineageMarginals
