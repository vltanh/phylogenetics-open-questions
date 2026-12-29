module

public import FoldingGap.Distinguish
public import FoldingGap.Ceiling

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type} {N : Graph V S} {v : V}

namespace Multi

theorem peak (ok : Multi N) : TreePoint N N.top := ok.top_branches

theorem representative {x : V} (ok : Multi N) (n : x ≠ N.root)
    (base : TreePoint N x ∨ ¬∃ w, TreePoint N w ∧ Reach N x w) :
    ∃ p, (TreePoint N p ∨ Boundary N p) ∧ ∀ z F, ProperSide N z F → (F p ↔ F x) := by
  by_cases yes : TreePoint N x ∨ Boundary N x
  · exact ⟨x,yes,fun _ _ _ => Iff.rfl⟩
  have no := base.resolve_left (fun h => yes (.inl h))
  obtain ⟨p,e⟩ := ok.has_parent n
  have d : p ≠ N.root := by
    intro eq
    rw [eq] at e
    simp [Arc,ok.root_children] at e
    exact yes (.inl (e.symm ▸ ok.peak))
  have prev : TreePoint N p ∨ ¬∃ w, TreePoint N w ∧ Reach N p w := by
    by_cases t : TreePoint N p
    · exact .inl t
    right
    rintro ⟨w,tw,q⟩
    rcases q.cases_head with rfl|⟨k,g,tail⟩
    · contradiction
    have same : x = k := by_contra (fun ne => t (ok.diversion e g ne))
    exact no ⟨w,tw,same.symm ▸ tail⟩
  obtain ⟨r,u,h⟩ := ok.representative d prev
  refine ⟨r,u,fun z F f => (h z F f).trans ?_⟩
  by_contra split
  exact yes (.inr (f.front e (fun eq => no (eq.symm ▸ f.interior ok)) split))
termination_by N.rank x
decreasing_by exact ok.increases _ _ e

theorem points (ok : Multi N) (a : Option S) :
    ∃ p, (TreePoint N p ∨ Boundary N p) ∧
      ∀ z F, ProperSide N z F → (F p ↔ F (anchored N a)) := by
  cases a with
  | none => exact ⟨N.top,.inl ok.peak,fun _ _ _ => Iff.rfl⟩
  | some a =>
    have d : N.leaf a ≠ N.root := fun h => ok.no_parent _ (h ▸ ok.leaf_arc a)
    have no : ¬∃ w, TreePoint N w ∧ Reach N (N.leaf a) w := by
      rintro ⟨w,t,q⟩
      rcases q.cases_head with rfl|⟨v,e,_⟩
      · simp [TreePoint,ok.leaf_children] at t
      · simp [Arc,ok.leaf_children] at e
    obtain ⟨p,u,f⟩ := ok.representative d (.inr no)
    exact ⟨p,u,fun z F g => (f z F g).trans (g.periphery ok a).symm⟩

variable [Fintype V]

theorem sample_count (ok : Multi N) [Fintype S]
    (distinct : ∀ a b : Option S, a ≠ b →
      ∃ z F, ProperSide N z F ∧ ¬ (F (anchored N a) ↔ F (anchored N b))) :
    Fintype.card S + 1 ≤ trees N + level N := by
  choose p hp using ok.points
  have inj : Function.Injective p := by
    intro a b h
    by_contra d
    obtain ⟨z,F,f,ne⟩ := distinct a b d
    exact ne (((hp a).2 _ _ f).symm.trans (by rw [h]; exact (hp b).2 _ _ f))
  let A := univ.image p
  let T := univ.filter (TreePoint N)
  let H := univ.filter (Boundary N)
  have card : A.card = Fintype.card S + 1 := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_option]
  have sub : A ⊆ T ∪ H := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    simpa [T,H] using (hp a).1
  have block : commonBlock N H :=
    ⟨fun _ m => ok.boundary_hybrid (mem_filter.mp m).2,
      fun _ m _ q => ok.boundary_together (mem_filter.mp m).2 (mem_filter.mp q).2⟩
  have bound : H.card ≤ level N := le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,block⟩)
  exact card.ge.trans ((card_le_card sub).trans ((card_union_le T H).trans (Nat.add_le_add_left bound _)))

end Multi

end FoldingGap
