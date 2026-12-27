module

public import ReflectiveLevel.Detection

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable [Fintype X] {A B : Finset X}

lemma grow_iff : c ∈ grow T A ↔ c ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, T a c b ∨ T b c a := by
  classical
  simp [grow]

lemma grows (T : Profile X) (A : Finset X) : A ⊆ grow T A :=
  fun _ h => grow_iff.mpr (.inl h)

lemma growth_step (sn : SNSet T B) (sub : A ⊆ B) : grow T A ⊆ B := by
  intro c hc
  rcases grow_iff.mp hc with p|⟨a,ha,b,hb,q⟩
  · exact sub p
  by_contra no
  have t := sn _ _ _ (sub ha) (sub hb) no
  exact q.elim t.1 t.2

lemma stable_growth : SNSet T A ↔ grow T A ⊆ A := by
  refine ⟨fun s => growth_step s Subset.rfl,?_⟩
  intro t i j l pi pj n
  exact ⟨fun u => n (t (grow_iff.mpr (.inr ⟨_,pi,_,pj,.inl u⟩))),
    fun u => n (t (grow_iff.mpr (.inr ⟨_,pi,_,pj,.inr u⟩)))⟩

lemma after_steps (T : Profile X) (A : Finset X) (n : ℕ) :
    SNSet T ((grow T)^[n] A) ∨ n+1 ≤ (grow T ((grow T)^[n] A)).card := by
  by_cases sn : SNSet T ((grow T)^[n] A)
  · exact .inl sn
  have strict := card_lt_card (show ((grow T)^[n] A) ⊂ grow T ((grow T)^[n] A) from
    ⟨grows _ _,mt stable_growth.mpr sn⟩)
  right
  suffices n ≤ ((grow T)^[n] A).card by omega
  clear strict
  rename' sn => s
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at s ⊢
    have no : ¬ SNSet T ((grow T)^[n] A) := by
      intro p
      have eq := Subset.antisymm (stable_growth.mp p) (grows _ _)
      exact s (eq.symm ▸ p)
    have lt := card_lt_card (show (grow T)^[n] A ⊂ grow T ((grow T)^[n] A) from
      ⟨grows _ _,mt stable_growth.mpr no⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih no) lt)

theorem least_closure {X : Type} [Fintype X] (T : Profile X) (A : Finset X) :
    A ⊆ closure T A ∧ SNSet T (closure T A) ∧
      ∀ B, SNSet T B → A ⊆ B → closure T A ⊆ B := by
  have steps (n : ℕ) : A ⊆ (grow T)^[n] A ∧
      ∀ B, SNSet T B → A ⊆ B → (grow T)^[n] A ⊆ B := by
    induction n with
    | zero => exact ⟨Subset.rfl,fun _ _ h => h⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨Subset.trans ih.1 (grows _ _),fun _ s h => growth_step s (ih.2 _ s h)⟩
  exact ⟨(steps _).1,(after_steps T A _).resolve_right
    (fun b => (Nat.not_succ_le_self _) (b.trans (card_le_univ _))),(steps _).2⟩

theorem pair_closure {X : Type} [Fintype X] [DecidableEq X] (T : Profile X)
    (w : WellFormed T) (d : Dense T) (A : Finset X) (sn : SNSet T A) (big : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ closure T {x,y} = A := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨C,g,xc⟩ := proper_cover w big hx
  obtain ⟨y,hy,yc⟩ := exists_of_ssubset g.2.1
  have eq := least_closure T {x,y}
  have cx := eq.1 (mem_insert_self _ _)
  have cy := eq.1 (mem_insert_of_mem (mem_singleton_self y))
  have sub := eq.2.2 A sn (by simp [insert_subset_iff,hx,hy])
  have le := (SNSet.laminar d g.2.2.1 eq.2.1 xc cx).resolve_right (fun t => yc (t cy))
  exact ⟨x,hx,y,hy,fun e => yc (e ▸ xc),Subset.antisymm sub
    (by_contra fun n => g.2.2.2 _ ⟨le,fun t => yc (t cy)⟩ ⟨sub,n⟩ eq.2.1)⟩

end ReflectiveLevel
