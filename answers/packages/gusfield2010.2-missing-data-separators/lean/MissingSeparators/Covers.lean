module

public import MissingSeparators.Monochrome

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {n : ℕ} {f g : Fin n → Bool} {S T : Set (Vertex n)}

theorem source_minimal (hn : 1 ≤ n) (c : Column n) (other : c ≠ .source) :
    MinimalSeparator piAdj ({(Column.source,false)} : Set (Vertex n)) (c,false) (c,true) := by
  obtain ⟨a,b,d⟩ := pendant c other
  refine ⟨a,b,d,fun T h => ?_⟩
  obtain ⟨x,hx,no⟩ := Set.exists_of_ssubset h
  have eq : T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun y hy => no ((show x = y from (Set.mem_singleton_iff.mp hx).trans
      (Set.mem_singleton_iff.mp (h.1 hy)).symm).symm ▸ hy)
  rw [eq]
  exact piAdj_connected hn _ _

theorem cut_not_left (f : Fin n → Bool) (i : Fin n) : ¬ Covered (cut f) (.left i) := by
  rintro ⟨a,b,d⟩
  exact d (.step (v := (Column.source,false)) a ((piAdj_iff _ _).mpr trivial)
    (.step (v := (Column.left i,true)) (by simp [cut,chosen]) ((piAdj_iff _ _).mpr rfl) (.here b)))

theorem no_self (S : Set (Vertex n)) : ¬Cross piAdj S S := by
  rintro ⟨x,hx,_,_,no,_⟩
  exact no hx

theorem no_source_cross (f : Fin n → Bool) :
    ¬Cross piAdj {(Column.source,false)} (cut f) := by
  rintro ⟨x,hx,y,hy,_,_,d⟩
  have path (z : Vertex n) (h : z ∈ cut f) :
      Avoid piAdj {(Column.source,false)} z (Column.target,false) := by
    rcases z with ⟨c,b⟩
    have e : b = false := h.1
    subst b
    cases c with
    | source | target => simp [cut,chosen] at h
    | left i =>
      exact .step (v := (Column.right i,false)) (by simp) ((piAdj_iff _ _).mpr rfl)
        (.step (v := (Column.target,false)) (by simp) ((piAdj_iff _ _).mpr trivial) (.here (by simp)))
    | right i =>
      exact .step (v := (Column.target,false)) (by simp) ((piAdj_iff _ _).mpr trivial) (.here (by simp))
  exact d ((path x hx).trans ((path y hy).reverse piAdj_symmetric))

theorem no_single_cross (S : Set (Vertex n)) (z : Vertex n) : ¬Cross piAdj S {z} := by
  rintro ⟨x,hx,y,hy,a,_,bad⟩
  have eq := (Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hx).symm
  rw [eq] at bad
  exact bad (.here a)

/-- `thm:cover` Each choice extends to a parallel legal cover of all same-character pairs. -/
theorem cut_solution (hn : 1 ≤ n) (f : Fin n → Bool) : MSPN (solution f) := by
  refine ⟨?_,?_,?_⟩
  · rintro S (rfl|h)
    · exact ⟨by simp [Legal],_,_,source_minimal hn .target (by simp)⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨cut_legal _,_,_,mono_cut _⟩
  · intro S h T k
    simp only [solution,Set.mem_insert_iff,Set.mem_singleton_iff] at h k
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact no_self _
    · exact no_source_cross _
    · exact no_single_cross _ _
    · exact no_self _
  · intro c
    by_cases h : c = Column.source
    · subst c
      have d := mono_cut f
      exact ⟨cut f,by simp [solution],d.1,d.2.1,d.2.2.1⟩
    · exact ⟨_,by simp [solution],pendant c h⟩

/-- `thm:cover` Both members of the cover are necessary within it. -/
theorem cut_essential (hn : 1 ≤ n) (f : Fin n → Bool) : essential (solution f) := by
  refine ⟨cut_solution hn f,fun P sub hp => sub.2 ?_⟩
  obtain ⟨S,a,c⟩ := hp.2.2 .source
  obtain ⟨T,b,d⟩ := hp.2.2 (.left ⟨0,hn⟩)
  have first := sub.1 a
  have second := sub.1 b
  simp only [solution,Set.mem_insert_iff,Set.mem_singleton_iff] at first second
  rcases first with rfl|rfl
  · exact False.elim (c.1 (by simp))
  rcases second with rfl|rfl
  · intro U h
    simp only [solution,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact b
    · exact a
  · exact False.elim (cut_not_left _ _ d)

/-- `thm:cover` Distinct choices give distinct inclusion-minimal covers. -/
theorem solution_injective : Function.Injective (solution (n := n)) := by
  intro f g e
  have h : cut f ∈ solution g := by rw [← e];simp [solution]
  simp only [solution,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  apply cut_injective
  exact h.resolve_left (fun a => (mono_cut f).1 (by rw [a];simp))

end MissingSeparators
