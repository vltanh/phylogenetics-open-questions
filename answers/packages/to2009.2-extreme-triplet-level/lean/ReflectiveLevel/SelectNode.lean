module

public import ReflectiveLevel.HardDefs
public import ReflectiveLevel.Kernel
public import ReflectiveLevel.Universal

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V X A B : Type} {E S : V → V → Prop} {P Q : V → Prop}
    {L : X → V} {ρ u v : V} {w : Bool → X} {T : Profile A} {k : ℕ}

abbrev Node (V X : Type) := V ⊕ Option (Option X)

def Attach (E : V → V → Prop) (L : X → V) (P : V → Prop) : Node V X → Node V X → Prop
  | inl u, inl v => E u v
  | inl u, inr (some (some x)) => u = L x
  | inl u, inr none => P u
  | inr none, inr (some none) => True
  | _,_ => False

def output (i : Option X) : Node V X := inr (some i)

def options (L : X → V) (w : Bool → X) (u : V) := ∃ b, u = L (w b)

def here (L : X → V) (x : X) (u : V) := u = L x

lemma prior_path (P : V → Prop) (L : X → V) (r : Path E u v) :
    Path (Attach E L P) (inl u) (inl v) :=
  path_map (f:=inl) (fun _ _ e => .single e) r

lemma before [Fintype V] (g : Real E ρ L) (P : V → Prop) :
    Free (Attach E L P) := by
  let height : Node V X → ℕ := fun x =>
    match x with
    | inl i => depth E i
    | inr none => Fintype.card V + 1
    | inr (some _) => Fintype.card V + 2
  have bound i : depth E i ≤ Fintype.card V := card_le_univ _
  apply increasing_free height
  rintro (a|_|⟨_⟩) (b|_|⟨_⟩) h <;> simp only [Attach,height] at *
  all_goals first | exact depth_inc g.dag h | have := bound a;omega | omega

lemma pin_old (g : Frame E ρ) (u) (P : V → Prop) (L : X → V) :
    Two (Inp (Attach E L P) (inl u)) := by
  rintro (a|_ |_) (b|_ |_) (c|_ |_) e f h ne <;> simp only [Inp,Attach] at *
  exact (g.pin _ e f h (fun q => ne (congrArg inl q))).imp (congrArg inl) (congrArg inl)

lemma join_old (h : Join (Attach E L P) (inl u)) : Join E u := by
  intro one
  apply h
  rintro (a|_|_) (b|_|_) e f <;> simp only [Inp,Attach] at *
  exact congrArg inl (one e f)

lemma pin_new (i : Option X) : One (Inp (Attach E L P) (output i)) := by
  cases i <;> rintro (a|_|_) (b|_|_) e f <;> simp [Inp,Attach,output] at *
  exact e.trans f.symm

lemma join_node {z} (h : Join (Attach E L P) z) :
    z = inr none ∨ ∃ v, Join E v ∧ z = inl v := by
  rcases z with v|_|i
  · exact .inr ⟨v,join_old h,rfl⟩
  · exact .inl rfl
  exact (h (pin_new i)).elim

lemma mass_attach [Fintype X] [Fintype V] :
    mass (Attach E L P) ≤ mass E + 1 := by
  classical
  have h : joins (Attach E L P) ⊆ insert (inr none) ((joins E).image inl) := by
    intro z e
    rcases join_node (mem_joins.mp e) with rfl|⟨v,j,rfl⟩
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_joins.mpr j))
  exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

lemma out_old (g : Real E ρ L) (w : Bool → X) (u) :
    Two (Attach E L (options L w) (inl u)) := by
  by_cases e : ∃ x, u = L x
  · obtain ⟨x,rfl⟩ := e
    apply pair_two (inr none) (output (some x))
    rintro (v|_|y) h
    · exact (g.leaf x _ h).elim
    · exact .inl rfl
    cases y with
    | none => contradiction
    | some y => exact .inr (congrArg (fun a => output (some a)) (g.inj h).symm)
  have none {z} (h : Attach E L (options L w) (inl u) z) : ∃ x, z = inl x ∧ E u x := by
    rcases z with t|_|(_|i)
    · exact ⟨t,rfl,h⟩
    · obtain ⟨b,k⟩ := h
      exact (e ⟨_,k⟩).elim
    · contradiction
    exact (e ⟨_,h⟩).elim
  intro a b c p q r ne
  obtain ⟨i,rfl,s⟩ := none p
  obtain ⟨j,rfl,t⟩ := none q
  obtain ⟨l,rfl,m⟩ := none r
  exact (g.pout _ s t m (fun a => ne (congrArg inl a))).imp (congrArg inl) (congrArg inl)

lemma out_thin (g : Real E ρ L) (h : Join E u) (w : Bool → X) :
    One (Attach E L (options L w) (inl u)) := by
  have ne (x) : u ≠ L x := fun e => h (e.symm ▸ g.tip x)
  have none {z} (a : Attach E L (options L w) (inl u) z) : ∃ x, z = inl x ∧ E u x := by
    rcases z with t|_|(_|i)
    · exact ⟨t,rfl,a⟩
    · obtain ⟨b,k⟩ := a
      exact (ne _ k).elim
    · contradiction
    exact (ne _ a).elim
  intro a b p q
  obtain ⟨i,rfl,s⟩ := none p
  obtain ⟨j,rfl,t⟩ := none q
  exact congrArg inl (g.thin h s t)

lemma out_none : One (Attach E L P (inr none)) := by
  rintro (i|_|(_|_)) (j|_|(_|_)) a b <;> simp [Attach] at *

lemma gate_real [Fintype V] (g : Real E ρ L) (w : Bool → X) :
    Real (Attach E L (options L w)) (inl ρ) output := by
  have r := fun x => prior_path (options L w) L (g.route x)
  have q : Path (Attach E L (options L w)) (inl ρ) (inr none) :=
    .tail (r (w false)) ⟨false,rfl⟩
  refine ⟨⟨before g _,?_,?_,?_,?_⟩,?_,?_,pin_new,?_⟩
  · rintro (u|_|a) (v|_|(_|i)) h <;> simp only [Attach,options] at h
    · exact prior_path _ _ (g.start h)
    · obtain ⟨b,rfl⟩ := h;exact r _
    · subst u;exact r _
    exact q
  · rintro (u|_|i)
    · exact pin_old g.toFrame _ _ _
    · apply pair_two (inl (L (w false))) (inl (L (w true)))
      rintro (v|_|x) h <;> simp only [Inp,Attach,options] at h
      obtain ⟨b,rfl⟩ := h
      cases b <;> simp
    exact one_two (pin_new _)
  · rintro (u|_|x)
    · exact out_old g _ _
    · exact one_two out_none
    apply one_two
    rintro (i|_|_) _ e <;> simp [Attach] at e
  · intro v h
    rcases join_node h with rfl|⟨x,p,rfl⟩
    · exact out_none
    exact out_thin g p w
  · rintro (_|i)
    · exact .tail q trivial
    exact .tail (r i) rfl
  · rintro a (v|_|x) <;> simp [output,Attach]
  exact fun i j e => Option.some.inj (Sum.inr.inj e)

end ReflectiveLevel.Hard
