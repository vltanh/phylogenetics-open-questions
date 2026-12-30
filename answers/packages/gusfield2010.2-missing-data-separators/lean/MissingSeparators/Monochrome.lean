module

public import MissingSeparators.Full
public import MissingSeparators.CoverDefs

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

theorem pendant (c : Column n) (other : c ≠ .source) :
    Covered ({(Column.source,false)} : Set (Vertex n)) c := by
  refine ⟨by simp [other],by simp,fun p => ?_⟩
  have q := p.reverse piAdj_symmetric
  cases q with
  | step h0 a k =>
    have e := (piAdj_iff _ _).mp a
    rename_i v
    rcases v with ⟨b,t⟩
    cases t with
    | true => exact False.elim e
    | false =>
      change b = parent c at e
      have he : parent c = .source := by cases c <;> simp_all [parent]
      exact k.start_not_mem (by simp [e,he])

theorem bypass (S : Set (Vertex n)) (out : (Column.source,true) ∉ S) :
    Avoid piAdj S (Column.source,false) (Column.source,true) ↔
    Avoid piAdj S (Column.source,false) (Column.target,false) := by
  constructor
  · intro p
    cases p.reverse piAdj_symmetric with
    | step h0 e q =>
      have d := (piAdj_iff _ _).mp e
      rename_i v
      rcases v with ⟨c,b⟩
      cases b with
      | true => exact False.elim d
      | false =>
        change c = Column.target at d
        subst c
        exact q.reverse piAdj_symmetric
  · intro p
    exact p.trans (.step (v := (Column.source,true)) (p.reverse piAdj_symmetric).start_not_mem
      ((piAdj_iff _ _).mpr rfl) (.here out))

theorem target_cut (hn : 1 ≤ n) :
    MinimalSeparator piAdj ({(Column.target,false)} : Set (Vertex n))
      (Column.source,false) (Column.source,true) := by
  refine ⟨by simp,by simp,fun p => ?_,fun T h => ?_⟩
  · exact (((bypass _ (by simp)).mp p).reverse piAdj_symmetric).start_not_mem (by simp)
  · obtain ⟨x,hx,a⟩ := Set.exists_of_ssubset h
    have eq : T = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun y hy => a ((show x = y from (Set.mem_singleton_iff.mp hx).trans
        (Set.mem_singleton_iff.mp (h.1 hy)).symm).symm ▸ hy)
    rw [eq]
    exact piAdj_connected hn _ _

/-- `thm:mono` Each branch selection minimally separates the two source states. -/
theorem mono_cut (f : Fin n → Bool) :
    MinimalSeparator piAdj (cut f) (Column.source,false) (Column.source,true) := by
  have base := (minimal_iff_choice (cut f)).mpr ⟨f,rfl⟩
  have out : (Column.source,true) ∉ cut f := by simp [cut]
  refine ⟨base.1,out,fun p => base.2.2.1 ((bypass _ out).mp p),fun T sub => ?_⟩
  exact (bypass _ (fun a => out (sub.1 a))).mpr (base.2.2.2 T sub)

/-- `thm:mono` The target singleton is the only additional minimal separator of the source states. -/
theorem mono_iff (hn : 1 ≤ n) (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source,false) (Column.source,true) ↔
      S = {(Column.target,false)} ∨ ∃ f, S = cut f := by
  constructor
  · intro m
    by_cases a : (Column.target,false) ∈ S
    · have h := target_cut hn
      refine Or.inl (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr a))
      by_contra bad
      exact h.2.2.1 (m.2.2.2 _ ⟨Set.singleton_subset_iff.mpr a,bad⟩)
    · refine Or.inr ((minimal_iff_choice S).mp ⟨m.1,a,
        fun p => m.2.2.1 ((bypass S m.2.1).mpr p),?_⟩)
      intro U hu
      exact (bypass U (fun b => m.2.1 (hu.1 b))).mp (m.2.2.2 U hu)
  · rintro (rfl|⟨f,rfl⟩)
    · exact target_cut hn
    · exact mono_cut f

/-- `thm:mono` The finite family consists exactly of the legal minimal separators of that pair. -/
theorem mono_family (hn : 1 ≤ n) (U : Finset (Vertex n)) :
    U ∈ monoFamily n ↔ Legal (U : Set (Vertex n)) ∧
      MinimalSeparator piAdj (U : Set (Vertex n)) (Column.source,false) (Column.source,true) := by
  rw [monoFamily,mem_insert,mono_iff hn]
  have e (f : Fin n → Bool) : (cutFin f : Set (Vertex n)) = cut f := by ext; simp
  constructor
  · rintro (rfl|m)
    · simp [Legal]
    · obtain ⟨f,_,rfl⟩ := mem_image.mp m
      rw [e f]
      exact ⟨cut_legal f,.inr ⟨f,rfl⟩⟩
  · rintro ⟨_,h|⟨f,h⟩⟩
    · exact .inl (coe_injective (by simpa using h))
    · exact .inr (mem_image.mpr ⟨f,mem_univ _,coe_injective ((e f).trans h.symm)⟩)

/-- `thm:mono` The family with the singleton has size two to the number of branches plus one. -/
theorem mono_size (n : ℕ) : (monoFamily n).card = 2 ^ n + 1 := by
  have out : ({(Column.target,false)} : Finset (Vertex n)) ∉ separatorFamily n := by
    intro e
    exact (family_sound _ e).2.2.1 (by simp)
  rw [monoFamily,card_insert_of_notMem out,separator_family_card]

/-- `thm:mono` These separators lie below the character cutoff. -/
theorem mono_small (hn : 1 ≤ n) (U : Finset (Vertex n)) (h : U ∈ monoFamily n) :
    U.card < Fintype.card (Column n) := by
  rw [column_card]
  rcases mem_insert.mp h with e|a
  · rw [e,card_singleton]
    omega
  obtain ⟨f,_,rfl⟩ := mem_image.mp a
  rw [cutFin_card]
  omega

end MissingSeparators
