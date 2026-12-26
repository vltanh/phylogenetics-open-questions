module
public import DominantTaxa.Lift
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem rooted_of_incoming (m : r ∈ V)
    (e : ∀ {a b}, (a,b) ∈ E → a ∈ V ∧ b ∈ V ∧ a < b)
    (i : ∀ x ∈ V, x ≠ r → (parents E x).Nonempty) : Rooted V E r := by
  have f (x) (h : x ∈ V) : r ≤ x := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases h' : x = r
      · exact h'.ge
      obtain ⟨a,l⟩ := i _ h h'
      obtain ⟨k,_,u⟩ := e (in_parents.mp l)
      exact (ih _ u k).trans u.le
  refine ⟨m,@e,?_,i⟩
  apply eq_empty_of_forall_notMem
  intro x l
  obtain ⟨k,_,u⟩ := e (in_parents.mp l)
  exact u.not_ge (f _ k)

def prune (E : Arcs) (x : ℕ) : Arcs :=
  (E.filter (fun e => e.1 ≠ x ∧ e.2 ≠ x)) ∪ (parents E x ×ˢ kids E x)

theorem prune_mem (m : Rooted V E r) :
    (a,b) ∈ prune E x ↔ a ≠ x ∧ b ≠ x ∧ ((a,b) ∈ E ∨ ((a,x) ∈ E ∧ (x,b) ∈ E)) := by
  simp only [prune,mem_union,mem_filter,mem_product,in_parents,in_kids]
  exact ⟨fun t => t.elim (fun h => ⟨h.2.1,h.2.2,.inl h.1⟩)
    (fun h => ⟨(m.top h.1).2.2.ne,(m.top h.2).2.2.ne',.inr h⟩),
    fun h => h.2.2.imp_left fun e => ⟨e,h.1,h.2.1⟩⟩

def moveStart (x d s : ℕ) := if s = x then d else s

def thin (E : Arcs) (x : ℕ) :=
  (kids E x).card ≤ 1 ∧ (∀ y, (x,y) ∈ E → (parents E x).card ≤ 1)

variable {d : ℕ}

theorem Rooted.pruned (m : Rooted V E r) (g : d ∈ V.erase x)
    (q : ∀ z, (x,z) ∈ E → z = d) :
    Rooted (V.erase x) (prune E x) (moveStart x d r) := by
  apply rooted_of_incoming
  · unfold moveStart
    split
    · exact g
    next k => exact mem_erase.mpr ⟨k,m.root⟩
  · intro a b t
    obtain ⟨u,v,h|⟨h,i⟩⟩ := (prune_mem m).mp t
    · obtain ⟨p,l,z⟩ := m.top h
      exact ⟨mem_erase.mpr ⟨u,p⟩,mem_erase.mpr ⟨v,l⟩,z⟩
    obtain ⟨p,_,z⟩ := m.top h
    obtain ⟨_,l,w⟩ := m.top i
    exact ⟨mem_erase.mpr ⟨u,p⟩,mem_erase.mpr ⟨v,l⟩,z.trans w⟩
  intro y l i
  obtain ⟨ne,v⟩ := mem_erase.mp l
  have yr : y ≠ r := by intro t;subst y;simp [moveStart,ne] at i
  obtain ⟨a,t⟩ := m.prev v yr
  by_cases u : a = x
  · subst a
    have xr : x ≠ r := by intro e;subst r;simp [moveStart,q y t] at i
    obtain ⟨b,o⟩ := m.prev (m.top t).1 xr
    exact ⟨b,in_parents.mpr ((prune_mem m).mpr ⟨(m.top o).2.2.ne,ne,.inr ⟨o,t⟩⟩)⟩
  exact ⟨a,in_parents.mpr ((prune_mem m).mpr ⟨u,ne,.inl t⟩)⟩

theorem flows.prune (h : flows V E s H) (m : Rooted V E r)
    (q : ∀ z, (x,z) ∈ E → z = d) :
    flows (V.erase x) (DominantTaxa.prune E x) (moveStart x d s) H := by
  intro y l c i
  obtain ⟨ne,v⟩ := mem_erase.mp l
  have yr : y ≠ s := by intro t;subst y;simp [moveStart,ne] at i
  obtain ⟨a,t,k⟩ := h _ v c yr
  by_cases u : a = x
  · subst a
    have xr : x ≠ s := by intro e;subst s;simp [moveStart,q y t] at i
    obtain ⟨b,o,z⟩ := h _ (m.top t).1 k xr
    exact ⟨b,(prune_mem m).mpr ⟨(m.top o).2.2.ne,ne,.inr ⟨o,t⟩⟩,z⟩
  exact ⟨a,(prune_mem m).mpr ⟨u,ne,.inl t⟩,k⟩

end DominantTaxa
