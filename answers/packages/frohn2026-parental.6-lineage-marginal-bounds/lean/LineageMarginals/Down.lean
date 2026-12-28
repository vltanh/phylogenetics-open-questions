module

public import LineageMarginals.Up

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


def parentChoices (J : Junction) (S : Finset ℕ) (w m loss : Table)
    (i : ℕ) (x : Configuration) : Set ℚ :=
  {l | ∃ y ∈ support S (J.region.set (J.parent i)), matched J i x y ∧
      l = loss (J.parent i) y + residual J w m i x}

def BestDown (J : Junction) (S : Finset ℕ) (w m loss : Table) (i : ℕ)
    (g : Configuration → ℚ) : Prop :=
  if i = J.root then g = residual J w m i else
    ∀ x ∈ support S (J.region.set i), IsLeast (parentChoices J S w m loss i x) (g x)

lemma best_down_exists (J : Junction) (S : Finset ℕ) (w m loss : Table) (i : ℕ) :
    ∃ g, BestDown J S w m loss i g := by
  classical
  by_cases hi : i = J.root
  · exact ⟨residual J w m i,by simp [BestDown,hi]⟩
  have h (x : Configuration) : ∃ l, x ∈ support S (J.region.set i) →
      IsLeast (parentChoices J S w m loss i x) l := by
    by_cases hx : x ∈ support S (J.region.set i)
    · let A := (support S (J.region.set (J.parent i))).filter fun y => matched J i x y
      have ha := project_support hx (J.separator i)
      have hn : A.Nonempty := ⟨_,mem_filter.mpr
        ⟨enlarge_support ha (sep_parent _ _),(support_fix ha Subset.rfl).symm⟩⟩
      obtain ⟨y,hy,hm⟩ := exists_min_image A (loss (J.parent i)) hn
      exact ⟨_,fun _ => ⟨⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,rfl⟩,by
        rintro _ ⟨z,hz,he,rfl⟩
        exact add_le_add_left (hm z (mem_filter.mpr ⟨hz,he⟩)) _⟩⟩
    exact ⟨0,fun hh => (hx hh).elim⟩
  choose g hg using h
  exact ⟨g,by rw [BestDown,ite_eq_right hi];exact hg⟩

lemma down_exists (hj : J.linkTree) (S : Finset ℕ) (w m : Table) :
    ∃ loss, DownPass J S w m loss := by
  have deps (i : ℕ) (hi : i ∈ J.region.ids) (l l' : Table) (g : Configuration → ℚ)
      (h : ∀ j ∈ J.region.ids, J.depth j < J.depth i → l j = l' j)
      (he : BestDown J S w m l i g) : BestDown J S w m l' i g := by
    by_cases hr : i = J.root
    · simpa only [BestDown,ite_eq_left hr] using he
    have h' := mem_erase.mpr ⟨hr,hi⟩
    simpa only [BestDown,ite_eq_right hr,parentChoices,
      h (J.parent i) (parent_id hj h') (deeper hj h')] using he
  obtain ⟨loss,hl⟩ := solve_constraints J.region.ids J.depth
    (fun i l => BestDown J S w m l i) (fun i _ l => best_down_exists J S w m l i) deps
  have hr := hl J.root (root_id hj)
  rw [BestDown,ite_eq_left rfl] at hr
  refine ⟨loss,fun _ _ => congrFun hr _,fun i hi => ?_⟩
  have h := hl i (mem_erase.mp hi).2
  rw [BestDown,ite_eq_right (mem_erase.mp hi).1] at h
  exact h

theorem relaxed_passes (J : Junction) (hj : J.linkTree) (S : Finset ℕ) (w : Table) :
    ∃ m loss, UpPass J S w m ∧ DownPass J S w m loss := by
  obtain ⟨m,hm⟩ := up_exists hj S w
  obtain ⟨loss,hl⟩ := down_exists hj S w m
  exact ⟨m,loss,hm,hl⟩

/-- `thm:sweep` Upward and downward passes on a junction tree. -/
theorem sweep_exists (J : Junction) (N : Network) (hj : J.valid N) (S : Finset ℕ) (w : Table) :
    ∃ m loss, UpPass J S w m ∧ DownPass J S w m loss := by
  exact relaxed_passes J hj.2.2 S w

variable {t : ℕ → Configuration} {w m loss : Table}

def earlier (J : Junction) (i : ℕ) := J.region.ids.filter fun j => J.depth j < J.depth i

lemma loss_lower (hj : J.linkTree) (hu : UpPass J S w m) (hd : DownPass J S w m loss)
    (ht : Coherent J S t) (hi : i ∈ J.region.ids) :
    loss i (t i) ≤ (∑ j ∈ earlier J i, residual J w m j (t j)) + residual J w m i (t i) := by
  induction i using (measure J.depth).wf.induction with
  | h i ih =>
    have h₀ (j : ℕ) (hj : j ∈ earlier J i) :=
      (hu _ (mem_filter.mp hj).1).1 _ (ht.1 _ (mem_filter.mp hj).1)
    by_cases hr : i = J.root
    · subst i
      rw [hd.1 _ (ht.1 _ hi)]
      exact le_add_of_nonneg_left (sum_nonneg h₀)
    have h' := mem_erase.mpr ⟨hr,hi⟩
    have hp := parent_id hj h'
    have hl := deeper hj h'
    have ihp := ih _ hl hp
    have hstep := (hd.2 i h' (t i) (ht.1 _ hi)).2
      ⟨t (J.parent i),ht.1 _ hp,ht.2 i h',rfl⟩
    refine hstep.trans (add_le_add_left (ihp.trans ?_) _)
    have hne : J.parent i ∉ earlier J (J.parent i) := by simp [earlier]
    rw [add_comm,← sum_insert (f:=fun j => residual J w m j (t j)) hne]
    refine sum_le_sum_of_subset_of_nonneg (insert_subset (mem_filter.mpr ⟨hp,hl⟩) ?_)
      (fun j h _ => h₀ j h)
    intro j h
    obtain ⟨hm,hj⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hm,hj.trans hl⟩

end LineageMarginals
