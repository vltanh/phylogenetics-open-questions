import DisplayedOrder.Rotations

namespace DisplayedOrder

variable {V : Type}

inductive Connected (es : List (Edge V)) : V → V → Prop
  | refl (v : V) : Connected es v v
  | edge (e : Edge V) : e ∈ es → Connected es e.u e.v
  | symm {u v : V} : Connected es u v → Connected es v u
  | trans {u v w : V} : Connected es u v → Connected es v w → Connected es u w

def componentSetoid (es : List (Edge V)) : Setoid V where
  r := Connected es
  iseqv := ⟨Connected.refl,Connected.symm,Connected.trans⟩

abbrev Component (es : List (Edge V)) := Quotient (componentSetoid es)
def component (es : List (Edge V)) (v : V) : Component es := Quotient.mk _ v
abbrev Solution (es : List (Edge V)) := {b : V → Bool // Meets es b}
abbrev NormalSolution (es : List (Edge V)) (v0 : V) := {b : Solution es // b.val v0 = false}

noncomputable instance [Fintype V] (es : List (Edge V)) : Fintype (Component es) := Fintype.ofFinite _
noncomputable instance [Fintype V] (es : List (Edge V)) : Fintype (Solution es) := Fintype.ofFinite _
noncomputable instance [Fintype V] (es : List (Edge V)) (v0 : V) : Fintype (NormalSolution es v0) := Fintype.ofFinite _

theorem xor_same (a b c : Bool) :
    Bool.xor (Bool.xor a c) (Bool.xor b c) = Bool.xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_cancel_right (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem xor_difference (a b c d p : Bool)
    (h : Bool.xor a b = p) (h' : Bool.xor c d = p) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> simp_all

theorem edge_component (es : List (Edge V)) (e : Edge V) (he : e ∈ es) :
    component es e.u = component es e.v := Quotient.sound (Connected.edge e he)

theorem difference_connected (es : List (Edge V)) (f g : Solution es)
    {u v : V} (h : Connected es u v) :
    Bool.xor (f.val u) (g.val u) = Bool.xor (f.val v) (g.val v) := by
  induction h with
  | refl => rfl
  | edge e he => exact xor_difference _ _ _ _ _ (f.property e he) (g.property e he)
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'

noncomputable def difference (es : List (Edge V)) (f g : Solution es) : Component es → Bool :=
  Quotient.lift (fun v => Bool.xor (f.val v) (g.val v))
    (fun _ _ h => difference_connected es f g h)

noncomputable def fromComponent (es : List (Edge V)) (f : Solution es)
    (h : Component es → Bool) : Solution es :=
  ⟨fun v => Bool.xor (f.val v) (h (component es v)),by
    intro e he
    change Bool.xor (Bool.xor (f.val e.u) (h (component es e.u)))
      (Bool.xor (f.val e.v) (h (component es e.v))) = e.parity
    rw [edge_component es e he]
    rw [xor_same]
    exact f.property e he⟩

/-- Every solution is a reference solution plus one free bit per connected
component. This equivalence supplies a complete enumeration, not only a count. -/
noncomputable def affineEquiv (es : List (Edge V)) (f : Solution es) :
    Solution es ≃ (Component es → Bool) where
  toFun := difference es f
  invFun := fromComponent es f
  left_inv g := by
    apply Subtype.ext
    funext v
    exact xor_cancel_left (f.val v) (g.val v)
  right_inv h := by
    funext c
    refine Quotient.inductionOn c ?_
    intro v
    exact xor_cancel_left (f.val v) (h (component es v))

theorem count_solutions [Fintype V] (es : List (Edge V)) (f : Solution es) :
    Fintype.card (Solution es) = 2 ^ Fintype.card (Component es) := by
  classical
  calc
    Fintype.card (Solution es) = Fintype.card (Component es → Bool) :=
      Fintype.card_congr (affineEquiv es f)
    _ = 2 ^ Fintype.card (Component es) := by simp

def addConstant (es : List (Edge V)) (f : Solution es) (c : Bool) : Solution es :=
  ⟨fun v => Bool.xor (f.val v) c,by
    intro e he
    rw [xor_same]
    exact f.property e he⟩

def normalize (es : List (Edge V)) (v0 : V) (f : Solution es) : NormalSolution es v0 :=
  ⟨addConstant es f (f.val v0),by cases h : f.val v0 <;> simp [addConstant,h]⟩

/-- One distinguished rotation removes the global reflection. -/
def reflectionEquiv (es : List (Edge V)) (v0 : V) :
    Solution es ≃ Bool × NormalSolution es v0 where
  toFun f := (f.val v0,normalize es v0 f)
  invFun p := addConstant es p.2.val p.1
  left_inv f := by
    apply Subtype.ext
    funext v
    exact xor_cancel_right (f.val v) (f.val v0)
  right_inv p := by
    rcases p with ⟨c,f⟩
    apply Prod.ext
    · change Bool.xor (f.val.val v0) c = c
      rw [f.property]
      cases c <;> rfl
    · apply Subtype.ext
      apply Subtype.ext
      funext v
      change Bool.xor (Bool.xor (f.val.val v) c)
        (Bool.xor (f.val.val v0) c) = f.val.val v
      rw [f.property]
      cases h : f.val.val v <;> cases c <;> rfl

theorem count_normalized [Fintype V] (es : List (Edge V)) (v0 : V)
    (f : Solution es) :
    Fintype.card (NormalSolution es v0) = 2 ^ (Fintype.card (Component es) - 1) := by
  classical
  have hn : 0 < Fintype.card (Component es) := by
    letI : Nonempty (Component es) := ⟨component es v0⟩
    exact Fintype.card_pos
  have hh := Fintype.card_congr (reflectionEquiv es v0)
  rw [count_solutions es f] at hh
  simp only [Fintype.card_prod,Fintype.card_bool] at hh
  have he : Fintype.card (Component es) = (Fintype.card (Component es) - 1) + 1 := by omega
  rw [he,pow_succ] at hh
  omega

inductive SignedWalk (es : List (Edge V)) : V → V → Bool → Prop
  | refl (u : V) : SignedWalk es u u false
  | edge (e : Edge V) : e ∈ es → SignedWalk es e.u e.v e.parity
  | symm {u v : V} {p : Bool} : SignedWalk es u v p → SignedWalk es v u p
  | trans {u v w : V} {p q : Bool} :
      SignedWalk es u v p → SignedWalk es v w q → SignedWalk es u w (Bool.xor p q)

theorem signed_walk_value (es : List (Edge V)) (f : Solution es)
    {u v : V} {p : Bool} (h : SignedWalk es u v p) :
    Bool.xor (f.val u) (f.val v) = p := by
  induction h with
  | refl u => cases f.val u <;> rfl
  | edge e he => exact f.property e he
  | symm h ih => rw [Bool.xor_comm]; exact ih
  | @trans u v w p q h h' ih ih' =>
      rw [← ih,← ih']
      cases f.val u <;> cases f.val v <;> cases f.val w <;> rfl

theorem odd_cycle_obstruction (es : List (Edge V)) (u : V)
    (h : SignedWalk es u u true) : ¬ Nonempty (Solution es) := by
  rintro ⟨f⟩
  have hh := signed_walk_value es f h
  cases f.val u <;> simp at hh

end DisplayedOrder
