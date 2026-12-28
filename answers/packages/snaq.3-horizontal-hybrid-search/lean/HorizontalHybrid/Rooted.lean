module

public import HorizontalHybrid.Temporal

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

def priority (age : RootVertex G → ℕ) (v : RootVertex G) :=
  2 * age v + if ∃ h, event G h ∧ v = embed h then 0 else 1

lemma Ages.strict (l : Ages G (orientedArcs G r dir) age) (n : IsSimpleBinaryCactus G)
    (p : a₀ ∈ orientedArcs G r dir) : priority age a₀.child < priority age a₀.parent := by
  have v := l.2 _ p
  by_cases m : a₀.hybrid
  · rw [ite_eq_left m] at v
    have e : ∃ x, event G x ∧ a₀.child = embed x ∧
        (∀ y, event G y → a₀.parent ≠ embed y) := by
      rcases mem_arcs.mp p with rfl|rfl|⟨e,_,rfl⟩
      · simp [birth] at m
      · simp [mate] at m
        exact ⟨_,⟨r,m,rfl⟩,rfl,fun _ _ => crown_ne _⟩
      simp [direct] at m
      refine ⟨_,⟨e,m,rfl⟩,?_,?_⟩
      · simp [direct,marked_bot _ m]
      rintro y ⟨f,a,rfl⟩
      simp [direct,marked_top _ m,Ne.symm (n.no_stack a m)]
    obtain ⟨x,a,q,w⟩ := e
    have g : ¬∃ y, event G y ∧ a₀.parent = embed y := by
      rintro ⟨y,u,z⟩
      exact w y u z
    unfold priority
    rw [v,ite_eq_right g,ite_eq_left (show ∃ y, event G y ∧ a₀.child = embed y from ⟨x,a,q⟩)]
    omega
  rw [ite_eq_right m] at v
  unfold priority
  split_ifs <;> omega

lemma Ages.decline (l : Ages G (orientedArcs G r dir) age) (n : IsSimpleBinaryCactus G)
    (p : Relation.TransGen (ReachStep (orientedArcs G r dir)) u₀ v₀) :
    priority age v₀ < priority age u₀ := by
  induction p with
  | single h =>
    obtain ⟨a,m,rfl,rfl⟩ := h
    exact l.strict n m
  | tail _ h ih =>
    obtain ⟨a,m,rfl,rfl⟩ := h
    exact lt_trans (l.strict n m) ih

lemma Screen.connected (s : Screen G r) (n : IsSimpleBinaryCactus G)
    (x : RootVertex G) :
    Relation.ReflTransGen (ReachStep (orientedArcs G r (orient r))) (crown G) x := by
  let A := orientedArcs G r (orient r)
  let U := Relation.ReflTransGen (ReachStep A) (crown G)
  let missing := univ.filter (fun v => ¬U v)
  by_contra bad
  obtain ⟨z,b,t⟩ := exists_max_image missing (priority (time r))
    ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  have d := (mem_filter.mp b).2
  rcases root_split z with rfl|⟨v,rfl⟩
  · exact d .refl
  have exist : 0 < indegree A (embed v) := by
    unfold A
    by_cases e : event G v
    · rw [s.two n e]
      omega
    rw [s.one n e]
    omega
  obtain ⟨a,m,w⟩ := has_input exist
  have g : ¬U a.parent := fun h => d (h.tail ⟨a,m,rfl,w⟩)
  have y := t _ (mem_filter.mpr ⟨mem_univ _,g⟩)
  have c := (s.time_works n).strict n m
  rw [w] at c
  exact c.not_ge y

lemma Screen.admissible (s : Screen G r) (n : IsSimpleBinaryCactus G) :
    AdmissibleRoot G r := by
  obtain ⟨a,b⟩ := crown_degrees r (orient r)
  have w := s.time_works n
  refine ⟨orient r,time r,⟨a,b,s.connected n,fun _ q => (w.decline n q).false,
    fun _ p => s.tip n p,?_⟩,w⟩
  intro x m
  have u := n.incidence r (orient r) x
  by_cases d : event G x
  · have j := s.two n d
    unfold event at d
    rw [ite_eq_left d]
    exact ⟨j,by omega⟩
  have j := s.one n d
  unfold event at d
  rw [ite_eq_right d]
  exact ⟨j,by omega⟩

end
end HorizontalHybrid
