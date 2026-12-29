module

public import LineageMarginals.Coherence

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


lemma solve_constraints {A : Type*} [Inhabited A] (I : Finset ℕ) (rank : ℕ → ℕ)
    (R : ℕ → (ℕ → A) → A → Prop)
    (chooseRow : ∀ i ∈ I, ∀ f, ∃ y, R i f y)
    (depends : ∀ i ∈ I, ∀ f g y, (∀ j ∈ I, rank j < rank i → f j = g j) → R i f y → R i g y) :
    ∃ f : ℕ → A, ∀ i ∈ I, R i f (f i) := by
  classical
  let step (i : ℕ) (prev : ∀ j, rank j < rank i → A) :=
    if h : i ∈ I then Classical.choose (chooseRow i h
      (fun j => if hh : rank j < rank i then prev j hh else default)) else default
  let f : ℕ → A := (measure rank).wf.fix (C:=fun _ => A) step
  refine ⟨f,fun i hi => ?_⟩
  have he : f i = step i (fun j _ => f j) := (measure rank).wf.fix_eq _ _
  rw [he]
  dsimp only [step]
  rw [dite_eq_left hi]
  refine depends i hi (fun j => if _hh : rank j < rank i then f j else default) f _ ?_
    (Classical.choose_spec _)
  exact fun j _ hj => dite_eq_left hj

def BestUp (J : Junction) (S : Finset ℕ) (w m : Table) (i : ℕ)
    (g : Configuration → ℚ) : Prop :=
  ∀ y ∈ support S (J.separator i),
    IsLeast {u | ∃ x ∈ support S (J.region.set i),
      x.project (J.separator i) = y ∧ u = rowValue J w m i x} (g y)

lemma best_up_exists (J : Junction) (S : Finset ℕ) (w m : Table) (i : ℕ) :
    ∃ g, BestUp J S w m i g := by
  have h (y : Configuration) : ∃ u, y ∈ support S (J.separator i) →
      IsLeast {u | ∃ x ∈ support S (J.region.set i),
        x.project (J.separator i) = y ∧ u = rowValue J w m i x} u := by
    by_cases hy : y ∈ support S (J.separator i)
    · let A := (support S (J.region.set i)).filter fun x => x.project (J.separator i) = y
      have hn : A.Nonempty := ⟨y,mem_filter.mpr
        ⟨enlarge_support hy (sep_sub _ _),support_fix hy Subset.rfl⟩⟩
      obtain ⟨x,hx,hm⟩ := exists_min_image A (rowValue J w m i) hn
      exact ⟨_,fun _ => ⟨⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩,by
        rintro _ ⟨z,hz,he,rfl⟩
        exact hm z (mem_filter.mpr ⟨hz,he⟩)⟩⟩
    exact ⟨0,fun hh => (hy hh).elim⟩
  choose g hg using h
  exact ⟨g,hg⟩

lemma up_exists (hj : J.linkTree) (S : Finset ℕ) (w : Table) : ∃ m, UpPass J S w m := by
  let rank := fun i => J.region.ids.sup J.depth - J.depth i
  have deps (i : ℕ) (_ : i ∈ J.region.ids) (m m' : Table) (g : Configuration → ℚ)
      (h : ∀ j ∈ J.region.ids, rank j < rank i → m j = m' j) (he : BestUp J S w m i g) :
      BestUp J S w m' i g := by
    have hv (x) : rowValue J w m' i x = rowValue J w m i x := by
      refine congrArg (_ + ·) (sum_congr rfl fun j hh => ?_)
      have hu : J.depth j ≤ J.region.ids.sup J.depth := le_sup (f:=J.depth) (child_id hh)
      have hd := child_deeper hj hh
      rw [h j (child_id hh) (by unfold rank;omega)]
    simpa only [BestUp,hv] using he
  obtain ⟨m,hm⟩ := solve_constraints J.region.ids rank (fun i m => BestUp J S w m i)
    (fun i _ m => best_up_exists J S w m i) deps
  refine ⟨m,fun i hi => ⟨?_,?_⟩⟩
  · intro x hx
    exact sub_nonneg.mpr ((hm i hi _ (project_support hx _)).2 ⟨x,hx,rfl,rfl⟩)
  intro y hy
  obtain ⟨x,hx,he,hv⟩ := (hm i hi y hy).1
  exact ⟨x,hx,he,by rw [residual,he,hv,sub_self]⟩

end LineageMarginals
