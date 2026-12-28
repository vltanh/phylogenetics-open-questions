module

public import HorizontalHybrid.Outside

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {G : Network} {a b x y z u v w h : Vertex G} {e f k r : Edge G}
  {c d : List (Vertex G)} {P Q : Edge G → Prop} {U : Vertex G → Prop}
variable {dir : Edge G → Bool} {A : List (Arc G)} {age : RootVertex G → ℕ}
    {a₀ : Arc G} {u₀ v₀ : RootVertex G}

open scoped Classical

lemma Ages.peak (l : Ages G (orientedArcs G r dir) age)
    (b : r ∉ G.hybrid) (n : IsSimpleBinaryCactus G) (t : HybridTriple c h u v)
    (z : Vertex G) (o : z = h ∨ z = u ∨ z = v) :
    ∃ x ∈ c, x ≠ h ∧ z ≠ x ∧ ∀ w ∈ c, age (embed w) ≤ age (embed x) := by
  obtain ⟨x,m,q⟩ := exists_max_image c.toFinset (fun a => age (embed a))
    ⟨h,List.mem_toFinset.mpr t.head⟩
  have a (w) (p : w ∈ c) := q w (List.mem_toFinset.mpr p)
  by_cases other : x = h ∨ x = u ∨ x = v
  · have top_age : age (embed x) = age (embed h) := by
      rcases other with rfl|rfl|rfl
      · rfl
      · exact l.parents t b
      exact l.parents t.flip b
    by_cases e : z = u
    · exact ⟨v,t.flip.left,n.parents t.flip,e.symm ▸ t.1,fun w p =>
        (a w p).trans_eq (top_age.trans (l.parents t.flip b).symm)⟩
    exact ⟨u,t.left,n.parents t,e,fun w p =>
      (a w p).trans_eq (top_age.trans (l.parents t b).symm)⟩
  have ne : z ≠ x := fun g => other (g ▸ o)
  exact ⟨x,List.mem_toFinset.mp m,fun g => other (Or.inl g),ne,a⟩

lemma Ages.exclude (l : Ages G (orientedArcs G r dir) age) (n : IsSimpleBinaryCactus G)
    (p : IsRooted G (orientedArcs G r dir)) (i : IsCycle G c) (t : HybridTriple c h u v)
    (o : z = h ∨ z = u ∨ z = v) : ¬ExcludedAt c z r := by
  intro ex
  have b := l.no_subdivision n p
  have zm : z ∈ c := by
    rcases o with rfl|rfl|rfl
    · exact t.head
    · exact t.left
    exact t.flip.left
  obtain ⟨x,m,d,j,q⟩ := l.peak b n t z o
  have g : 0 < (inSet r dir x).card := by
    rw [← n.input,p.local_input n]
    split <;> omega
  obtain ⟨e,k⟩ := card_pos.mp g
  have f := inSet_mem.mp k
  refine p.no_entry n i m j zm f ?_ ex
  intro oe
  have ne : e ≠ r := fun z => ex.1 (z ▸ oe)
  have t' := f.terminal ne
  have a : e ∉ G.hybrid := fun u => d ((f.mark u b).symm.trans (t.child u oe))
  have y : direct dir e ∈ orientedArcs G r dir :=
    mem_arcs.mpr (Or.inr (Or.inr ⟨_,ne,rfl⟩))
  have g' : age (embed x) < age (embed (top dir e)) := by
    simpa [direct,a,t'] using l.2 _ y
  exact g'.not_ge (q _ (oe.mem (way dir e).left))

/-- `thm:root` The exclusions are necessary and sufficient for a horizontal rooting. -/
theorem Proof.admissible_iff_screen (G : Network) (hG : IsSimpleBinaryCactus G) (e : Edge G) :
    AdmissibleRoot G e ↔ Screen G e := by
  refine ⟨?_,fun s => s.admissible hG⟩
  rintro ⟨dir,age,p,l⟩
  refine ⟨l.no_subdivision hG p,fun c h u v i t => ?_⟩
  exact ⟨l.exclude hG p i t (Or.inl rfl),l.exclude hG p i t (Or.inr (Or.inl rfl)),
    l.exclude hG p i t (Or.inr (Or.inr rfl))⟩

end
end HorizontalHybrid
