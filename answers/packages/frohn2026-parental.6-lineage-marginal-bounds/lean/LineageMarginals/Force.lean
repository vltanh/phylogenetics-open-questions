module

public import LineageMarginals.Complete

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


variable {t : ℕ → Configuration} {w m loss : Table}

lemma force_row (hj : J.linkTree) (hu : UpPass J S w m) (ht : Coherent J S t)
    (hi : i ∈ J.region.ids) (hx : x ∈ support S (J.region.set i))
    (ha : i ≠ J.root → matched J i x (t (J.parent i))) :
    ∃ u, Coherent J S u ∧ u i = x ∧
      totalRows J w u ≤ totalRows J w t + residual J w m i x := by
  let A := insert i (earlier J i)
  let f : ℕ → Configuration := Function.update t i x
  have ha' : A ⊆ J.region.ids := insert_subset hi (filter_subset _ _)
  have h₁ (j : ℕ) (hj : J.depth j < J.depth i) : f j = t j :=
    Function.update_of_ne (show j ≠ i from fun he => (lt_irrefl _ (he ▸ hj : J.depth i < J.depth i))) _ _
  have hs (j : ℕ) (h : j ∈ A) : f j ∈ support S (J.region.set j) := by
    rcases mem_insert.mp h with rfl|h
    · simpa [f] using hx
    rw [h₁ _ (mem_filter.mp h).2]
    exact ht.1 _ (mem_filter.mp h).1
  have hc (j : ℕ) (h : j ∈ A) (hr : j ≠ J.root) :
      J.parent j ∈ A ∧ matched J j (f j) (f (J.parent j)) := by
    have h' := mem_erase.mpr ⟨hr,ha' h⟩
    have hj₀ : J.depth j ≤ J.depth i := (mem_insert.mp h).elim
      (fun he => by rw [he]) (fun ht => (mem_filter.mp ht).2.le)
    have hd := (deeper hj h').trans_le hj₀
    refine ⟨mem_insert_of_mem (mem_filter.mpr ⟨parent_id hj h',hd⟩),?_⟩
    rw [h₁ _ hd]
    rcases mem_insert.mp h with rfl|h
    · simpa [f] using ha hr
    rw [h₁ _ (mem_filter.mp h).2]
    exact ht.2 _ h'
  obtain ⟨u,hc',hu',hz⟩ := complete_partial hj hu A f ha' hs hc
  have he : u i = x := by rw [hu' _ (mem_insert_self _ _)];simp [f]
  refine ⟨u,hc',he,?_⟩
  have hne : i ∉ earlier J i := by simp [earlier]
  have hs₁ : (∑ j ∈ J.region.ids, residual J w m j (u j)) =
      residual J w m i x + ∑ j ∈ earlier J i, residual J w m j (t j) := by
    rw [← sum_subset ha' hz]
    unfold A
    rw [sum_insert hne,he]
    refine congrArg (_ + ·) (sum_congr rfl fun j hm => ?_)
    rw [hu' _ (mem_insert_of_mem hm),h₁ _ (mem_filter.mp hm).2]
  have hs₂ : (∑ j ∈ earlier J i, residual J w m j (t j)) ≤
      ∑ j ∈ J.region.ids, residual J w m j (t j) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j h _ => (hu _ h).1 _ (ht.1 _ h))
  rw [total_residual hj ht w m,total_residual hj hc' w m,hs₁]
  linarith

lemma branch_attain (hj : J.linkTree) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (hi : i ∈ J.region.ids) (hx : x ∈ support S (J.region.set i)) :
    ∃ u, Coherent J S u ∧ u i = x ∧ totalRows J w u = m J.root ∅ + loss i x := by
  induction i using (measure J.depth).wf.induction generalizing x with
  | h i ih =>
    suffices he : ∃ u, Coherent J S u ∧ u i = x ∧ totalRows J w u ≤ m J.root ∅ + loss i x by
      obtain ⟨u,hc,rfl,h⟩ := he
      exact ⟨u,hc,rfl,le_antisymm h (branch_bound hj hu hd hc hi)⟩
    by_cases hr : i = J.root
    · subst i
      obtain ⟨t,ht,he⟩ := up_minimum hj hu
      rw [hd.1 x hx,← he]
      exact force_row hj hu ht hi hx (fun h => (h rfl).elim)
    have h' := mem_erase.mpr ⟨hr,hi⟩
    obtain ⟨y,hy,hmatch,he⟩ := (hd.2 i h' x hx).1
    obtain ⟨t,ht,hx',hv⟩ := ih _ (deeper hj h') (parent_id hj h') hy
    rw [he,← add_assoc,← hv]
    exact force_row hj hu ht hi hx (by rw [hx'];exact fun _ => hmatch)

theorem relaxed_row (J : Junction) (hj : J.linkTree) (S : Finset ℕ)
    (w m loss : Table) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (i : ℕ) (hi : i ∈ J.region.ids) (x : Configuration) (hx : x ∈ support S (J.region.set i)) :
    IsLeast {c | ∃ t, Coherent J S t ∧ t i = x ∧ totalRows J w t = c}
      (m J.root ∅ + loss i x) := by
  refine ⟨branch_attain hj hu hd hi hx,?_⟩
  rintro _ ⟨t,ht,rfl,rfl⟩
  exact branch_bound hj hu hd ht hi

/-- `thm:sweep` Exact costs at prescribed rows on a junction tree. -/
theorem prescribed_row (J : Junction) (N : Network) (hj : J.valid N) (S : Finset ℕ)
    (w m loss : Table) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (i : ℕ) (hi : i ∈ J.region.ids) (x : Configuration) (hx : x ∈ support S (J.region.set i)) :
    IsLeast {c | ∃ t, Coherent J S t ∧ t i = x ∧ totalRows J w t = c}
      (m J.root ∅ + loss i x) := by
  exact relaxed_row J hj.2.2 S w m loss hu hd i hi x hx

end LineageMarginals
