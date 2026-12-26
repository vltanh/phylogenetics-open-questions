module

public import Mathlib.Tactic
public import Mathlib.Logic.Equiv.Option

@[expose] public section
namespace NetworkRankings

variable {P J : Type*}

/-- Each graph edge has two endpoint incidences, in either input order. -/
abbrev Ends (P J : Type*) := J → Bool → P

inductive Core (P J : Type*)
  | root | low (u : P) | gate (e : J) (side : Bool) | hybrid (e : J)
  deriving DecidableEq, Fintype

inductive Leaf (P J : Type*)
  | root (side : Bool) | low (u : P) (side : Bool) | gate (e : J) (side : Bool) | hybrid (e : J)
  deriving DecidableEq, Fintype

abbrev Vertex (P J : Type*) := Core P J ⊕ Leaf P J

def parent : Leaf P J → Core P J
  | .root _ => .root
  | .low u _ => .low u
  | .gate e s => .gate e s
  | .hybrid e => .hybrid e

def coreArc (G : Ends P J) : Core P J → Core P J → Prop
  | .root, .low _ => True
  | .low u, .gate e s => G e s = u
  | .gate e _, .hybrid f => e=f
  | _, _ => False

def arc (G : Ends P J) : Vertex P J → Vertex P J → Prop
  | .inl u, .inl v => coreArc G u v
  | .inl u, .inr x => parent x = u
  | .inr _, _ => False

def isHybrid : Core P J → Prop
  | .hybrid _ => True
  | _ => False

def depth : Core P J → ℕ
  | .root => 0
  | .low _ => 1
  | .gate _ _ => 2
  | .hybrid _ => 3

def height : Vertex P J → ℕ
  | .inl u => depth u
  | .inr x => depth (parent x)+1

theorem unit_arc (G : Ends P J) {u v : Vertex P J} (h : arc G u v) : height v = height u+1 := by
  cases u with
  | inr => cases h
  | inl u =>
    cases v with
    | inr x => change parent x=u at h; simp [height,h]
    | inl v => cases u <;> cases v <;> simp_all [arc,coreArc,height,depth]

theorem height_le_four (v : Vertex P J) : height v≤4 := by
  cases v with
  | inl u => cases u <;> simp [height,depth]
  | inr x => cases x <;> simp [height,parent,depth]

def privateLeaf : Core P J → Leaf P J
  | .root => .root false
  | .low u => .low u false
  | .gate e s => .gate e s
  | .hybrid e => .hybrid e

theorem private_child (G : Ends P J) (u : Core P J) :
    arc G (.inl u) (.inr (privateLeaf u)) ∧
      ∀ v, arc G v (.inr (privateLeaf u)) → v=.inl u := by
  have eq : parent (privateLeaf u)=u := by cases u <;> rfl
  exact ⟨eq,fun v h => by cases v with
    | inl w => exact congrArg _ (eq.symm.trans h).symm
    | inr => cases h⟩

theorem leaves_terminal (G : Ends P J) (x : Leaf P J) :
    (∀ v, ¬arc G (.inr x) v) ∧ ∀ v, arc G v (.inr x) ↔ v=.inl (parent x) := by
  constructor
  · intro v; cases v <;> simp [arc]
  · intro v; cases v <;> simp [arc,eq_comm]

theorem root_free (G : Ends P J) (u : Vertex P J) : ¬arc G u (.inl .root) := by
  cases u with
  | inr => exact id
  | inl u => cases u <;> exact id

theorem parents_low (G : Ends P J) (u : P) (v : Vertex P J) :
    arc G v (.inl (.low u)) ↔ v=.inl .root := by
  cases v with
  | inr => simp [arc]
  | inl v => cases v <;> simp [arc,coreArc]

theorem parents_gate (G : Ends P J) (e : J) (b : Bool) (v : Vertex P J) :
    arc G v (.inl (.gate e b)) ↔ v=.inl (.low (G e b)) := by
  cases v with
  | inr => simp [arc]
  | inl v => cases v <;> simp [arc,coreArc,eq_comm]

theorem parents_hybrid (G : Ends P J) (e : J) (v : Vertex P J) :
    arc G v (.inl (.hybrid e)) ↔ v=.inl (.gate e false) ∨ v=.inl (.gate e true) := by
  cases v with
  | inr => simp [arc]
  | inl v =>
    cases v with
    | gate f b => cases b <;> simp [arc,coreArc]
    | _ => simp [arc,coreArc]

theorem child_hybrid (G : Ends P J) (e : J) (v : Vertex P J) :
    arc G (.inl (.hybrid e)) v ↔ v=.inr (.hybrid e) := by
  cases v with
  | inl v => cases v <;> simp [arc,coreArc]
  | inr x => cases x <;> simp [arc,parent]

theorem tree_outdegree_at_least_two (G : Ends P J) (u : Core P J) (ht : ¬isHybrid u) :
    ∃ s t : Vertex P J, s≠t ∧ arc G (.inl u) s ∧ arc G (.inl u) t := by
  cases u with
  | root => exact ⟨.inr (.root false),.inr (.root true),by simp,rfl,rfl⟩
  | low u => exact ⟨.inr (.low u false),.inr (.low u true),by simp,rfl,rfl⟩
  | gate e b => exact ⟨.inr (.gate e b),.inl (.hybrid e),by simp,rfl,rfl⟩
  | hybrid e => exact (ht trivial).elim

theorem rooted (G : Ends P J) (v : Vertex P J) :
    Relation.ReflTransGen (arc G) (.inl .root) v := by
  have inside (u : Core P J) : Relation.ReflTransGen (arc G) (.inl .root) (.inl u) := by
    have low (u : P) : Relation.ReflTransGen (arc G) (.inl .root) (.inl (.low u)) :=
      .single trivial
    have gate (e : J) (s : Bool) : Relation.ReflTransGen (arc G) (.inl .root) (.inl (.gate e s)) :=
      (low (G e s)).tail rfl
    cases u with
    | root => exact .refl
    | low u => exact low u
    | gate e s => exact gate e s
    | hybrid e => exact (gate e false).tail rfl
  cases v with
  | inl u => exact inside u
  | inr x => exact (inside (parent x)).tail rfl

abbrev Symbol (P J : Type*) := P ⊕ J
abbrev Event (P J : Type*) := Option (Symbol P J)

def event : Core P J → Event P J
  | .root => none
  | .low u => some (.inl u)
  | .gate e _ | .hybrid e => some (.inr e)

def repr : Event P J → Core P J
  | none => .root
  | some (.inl u) => .low u
  | some (.inr e) => .hybrid e

@[simp] theorem event_repr (x : Event P J) : event (repr x)=x := by
  rcases x with _|(_|_) <;> rfl

def retArc (G : Ends P J) (u v : Core P J) := coreArc G u v ∧ isHybrid v

theorem event_fibre (G : Ends P J) (u v : Core P J) :
    Relation.EqvGen (retArc G) u v ↔ event u = event v := by
  constructor
  · intro h
    induction h with
    | rel u v h => cases u <;> cases v <;> simp_all [retArc,coreArc,isHybrid,event]
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  · have link (u : Core P J) : Relation.EqvGen (retArc G) u (repr (event u)) := by
      cases u with
      | gate e s => exact .rel _ _ ⟨rfl,trivial⟩
      | _ => exact .refl _
    intro eq
    have hu := link u
    rw [eq] at hu
    exact .trans _ _ _ hu (.symm _ _ (link v))

/-- All event precedence arcs, directly read from the constructed network. -/
def eventArc (G : Ends P J) (a b : Event P J) :=
  ∃ u v, coreArc G u v ∧ ¬isHybrid v ∧ event u=a ∧ event v=b

def incidenceArc (G : Ends P J) (a b : Symbol P J) : Prop :=
  ∃ e s, a=.inl (G e s) ∧ b=.inr e

theorem event_arc_iff (G : Ends P J) (a b : Event P J) :
    eventArc G a b ↔ (a=none ∧ ∃ u:P,b=some (.inl u)) ∨
      ∃ x y, a=some x ∧ b=some y ∧ incidenceArc G x y := by
  constructor
  · rintro ⟨u,v,h,ht,rfl,rfl⟩
    cases u with
    | root => cases v <;> simp_all [coreArc,isHybrid,event]
    | low u =>
      cases v with
      | gate e s =>
        exact Or.inr ⟨_,_,rfl,rfl,e,s,congrArg Sum.inl h.symm,rfl⟩
      | _ => cases h
    | gate e s => cases v <;> simp_all [coreArc,isHybrid]
    | hybrid e => cases v <;> cases h
  · rintro (⟨rfl,u,rfl⟩|⟨_,_,rfl,rfl,e,s,rfl,rfl⟩)
    · exact ⟨.root,.low u,trivial,id,rfl,rfl⟩
    · exact ⟨.low (G e s),.gate e s,rfl,id,rfl,rfl⟩

end NetworkRankings
