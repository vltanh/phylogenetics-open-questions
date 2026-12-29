module
public import EditDetour.Fork
public section
namespace EditDetour

private theorem consume_cons {Q A} {g : Q → A → Q → Prop} {u v w} {a : Option A} {xs : List A}
    (h : consume g u a v) (p : Walk g v xs w) : Walk g u (prepend a xs) w := by
  cases a with
  | none => have he : u=v := h; simpa [prepend,he] using p
  | some a => exact .cons h p

private theorem consume_inv {Q A} {g : Q → A → Q → Prop} {u w} {a : Option A} {xs : List A}
    (p : Walk g u (prepend a xs) w) : ∃ v, consume g u a v ∧ Walk g v xs w := by
  cases a with
  | none => exact ⟨u,rfl,p⟩
  | some a => cases p with | cons h r => exact ⟨_,h,r⟩

private theorem sound {Q R A} [DecidableEq A] {g : Q → A → Q → Prop} {h : R → A → R → Prop}
    {p q : Vertex Q R} {z : List A} (j : Run (ProductEdge g h) p z q) :
    ∃ x y d, Walk g p.1 x q.1 ∧ Walk h p.2.1 y q.2.1 ∧ Fork false x y z d ∧ p.2.2 = q.2.2+d := by
  induction j with
  | nil p => exact ⟨[],[],0,.nil _,.nil _,.nil,by simp⟩
  | cons c e _ ih =>
    obtain ⟨x,y,d,wx,wy,f,hc⟩ := ih
    cases e with
    | left e => exact ⟨_,_,_,.cons e wx,wy,.left _ f,by dsimp at hc ⊢; omega⟩
    | right e => exact ⟨_,_,_,wx,.cons e wy,.right _ f,by dsimp at hc ⊢; omega⟩
    | emit c a b e j =>
      exact ⟨_,_,_,consume_cons e wx,consume_cons j wy,.emit c a b (by simp) f,by dsimp at hc ⊢; omega⟩

private theorem complete {Q R A} [DecidableEq A] {g : Q → A → Q → Prop} {h : R → A → R → Prop}
    {x y z : List A} {d : Nat} (f : Fork false x y z d)
    {u u' v v'} (wx : Walk g u x u') (wy : Walk h v y v') (t : Nat) :
    Run (ProductEdge g h) (u,v,t+d) z (u',v',t) := by
  induction f generalizing u v with
  | nil => cases wx; cases wy; exact .nil _
  | left a _ ih =>
    cases wx with
    | cons e r =>
      have go := Run.cons none (ProductEdge.left e) (ih r wy)
      simpa [prepend,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using go
  | right b _ ih =>
    cases wy with
    | cons e r =>
      have go := Run.cons none (ProductEdge.right e) (ih wx r)
      simpa [prepend,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using go
  | emit c a b _ _ ih =>
    obtain ⟨_,e,r⟩ := consume_inv wx
    obtain ⟨_,j,s⟩ := consume_inv wy
    have go := Run.cons (some c) (ProductEdge.emit c a b e j) (ih r s)
    simpa [prepend,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using go

/-- Each accepted path produces exactly a center with the requested absolute budget. -/
theorem graph_language {Q R A} [DecidableEq A] (g : Q → A → Q → Prop) (h : R → A → R → Prop)
    (u u' : Q) (v v' : R) (B : Nat) (z : List A) :
    (∃ t, Run (ProductEdge g h) (u,v,B) z (u',v',t)) ↔
      ∃ x y, Walk g u x u' ∧ Walk h v y v' ∧ edit z x + edit z y ≤ B := by
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨x,y,d,j,k,f,hc⟩ := sound p
    exact ⟨x,y,j,k,((fork_optimum z x y).2 _ f).trans (by dsimp at hc; omega)⟩
  · rintro ⟨x,y,j,k,hB⟩
    let d := edit z x + edit z y
    refine ⟨B-d,?_⟩
    have eqB : B-d+d = B := Nat.sub_add_cancel hB
    have run := complete (fork_optimum z x y).1 j k (B-d)
    change Run (ProductEdge g h) (u,v,B-d+d) z (u',v',B-d) at run
    rw [eqB] at run
    exact run

/-- A decreasing input height plus remaining budget gives a topological order. -/
theorem acyclic {Q R A} [DecidableEq A] {g : Q → A → Q → Prop} {h : R → A → R → Prop}
    (U : Q → Nat) (V : R → Nat) (gu : ∀ a c b, g a c b → U b < U a)
    (hv : ∀ a c b, h a c b → V b < V a) {p q : Vertex Q R} {c : Option A}
    (e : ProductEdge g h p c q) :
    U q.1 + V q.2.1 + q.2.2 < U p.1 + V p.2.1 + p.2.2 := by
  cases e with
  | left e => have := gu _ _ _ e; dsimp; omega
  | right e => have := hv _ _ _ e; dsimp; omega
  | emit c a b e j =>
    cases a <;> cases b
    · simp_all [consume,armCost]
    · have hh := hv _ _ _ j; simp_all [consume]; omega
    · have gh := gu _ _ _ e; simp_all [consume]; omega
    · have hh := hv _ _ _ j; have gh := gu _ _ _ e; dsimp; omega

end EditDetour
