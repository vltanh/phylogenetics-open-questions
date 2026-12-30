module

public import ReflectiveLevel.SelectMask

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V X A B Y Z J K : Type} {E S : V → V → Prop}
    {L : X → V} {ρ : V} {T : Profile A} {k : ℕ} {F : J → X → A} {H : K → Y → A}

def Wide (T : Profile A) (i j l : A) := (i = j ∧ i ≠ l) ∨ T i j l

def Attain (E : V → V → Prop) (L : X → V) (i j l : X) :=
   ∃ S, Sel E S ∧ Close S (L i) (L j) (L l)

structure Circuit (T : Profile A) (F : J → X → A) (k : ℕ) : Prop where
  seed : Nonempty J
  build : ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (ρ : V) (L : X → V),
    Real E ρ L ∧ mass E ≤ k ∧
    (∀ p i j l, Wide T (F p i) (F p j) (F p l) → Attain E L i j l) ∧
    (∀ i j l, Attain E L i j l → ∃ p, F p i = F p j ∨ T (F p i) (F p j) (F p l))

lemma mass_zero [Fintype V] (h : Cap E 0) : mass E ≤ 0 := by
  by_contra! hi
  obtain ⟨v,e⟩ := card_pos.mp hi
  have pos := card_pos.mpr (show (region fun a => Join E a ∧ Path (Ring E) v a).Nonempty
    from ⟨v,mem_region.mpr ⟨mem_joins.mp e,.refl⟩⟩)
  exact pos.not_ge (h v)

lemma circuit_start (r : ReflectCap T 0) : Circuit T (fun (_ : Unit) (x : A) => x) 0 := by
  obtain ⟨s,N,b,c,rfl⟩ := r
  refine ⟨inferInstance,Fin s,inferInstance,N.Arc,N.root,N.label,graph b,
    mass_zero ((cap_iff b).mpr c),?_,?_⟩
  · rintro _ i j l (⟨rfl,ne⟩|h)
    · obtain ⟨S,a⟩ := exists_sel N.Arc
      exact ⟨S,a,_,.refl,.refl,fun x => (graph b).incomparable ne (path_sub a.sub x)⟩
    rw [display_eq b] at h
    exact h.2
  intro i j l h
  refine ⟨(),?_⟩
  by_cases e : i = j
  · exact .inl e
  right
  rw [display_eq b]
  obtain ⟨S,a,t⟩ := h
  refine ⟨⟨e,?_,?_⟩,S,a,t⟩
  · obtain ⟨_,p,_,no⟩ := t
    exact fun e => no (e ▸ p)
  obtain ⟨_,_,p,no⟩ := t
  exact fun e => no (e ▸ p)

lemma Circuit.change (c : Circuit T F k) (m : Y → X) (inj : Function.Injective m)
    (forward : ∀ p, ∃ q, ∀ i, H p i = F q (m i))
    (back : ∀ q, ∃ p, ∀ i, H p i = F q (m i)) : Circuit T H k := by
  obtain ⟨V,fi,E,ρ,L,g,cost,a,b⟩ := c.build
  refine ⟨?_,V,fi,E,ρ,L ∘ m,g.pull inj,cost,?_,?_⟩
  · obtain ⟨q⟩ := c.seed
    obtain ⟨p,_⟩ := back q
    exact ⟨p⟩
  · intro p i j l h
    obtain ⟨q,r⟩ := forward p
    rw [r,r,r] at h
    exact a _ _ _ _ h
  intro i j l h
  obtain ⟨q,e⟩ := b _ _ _ h
  obtain ⟨p,r⟩ := back q
  exact ⟨p,by rw [r,r,r];exact e⟩

def step (F : J → X → A) (u : Bool → X) (p : J × Bool) (i : Option X) :=
  F p.1 (i.getD (u p.2))

lemma Circuit.pick [Fintype X] (c : Circuit T F k) (w : Bool → X) : Circuit T (step F w) (k+1) := by
  obtain ⟨V,fi,E,ρ,L,g,cost,a,b⟩ := c.build
  have := c.seed
  refine ⟨inferInstance,Node V X,inferInstance,Attach E L (options L w),inl ρ,output,
    gate_real g _,mass_attach.trans (Nat.add_le_add_right cost _),?_,?_⟩
  · rintro ⟨y,z⟩ i j l h
    obtain ⟨S,s,u,p,q,no⟩ := a y (i.getD (w z)) (j.getD (w z)) (l.getD (w z)) h
    exact ⟨_,attach_forward s L w z,inl u,fold_path p,fold_path q,fun t => no (unfold_path t)⟩
  rintro i j l ⟨R,s,h⟩
  obtain ⟨z,S,r,rfl⟩ := attach_reverse s
  rcases project_close r g w z h with t|eq
  · obtain ⟨y,v⟩ := b _ _ _ ⟨S,r,t⟩
    exact ⟨(y,z),v⟩
  obtain ⟨y⟩ := c.seed
  exact ⟨(y,z),.inl (congrArg _ eq)⟩

def layer (F : J → X → A) (u : Y → Bool → X) (p : J × (Y → Bool)) : X ⊕ Y → A :=
  Sum.elim (F p.1) (fun y => F p.1 (u y (p.2 y)))

def part (F : J → X → A) (u : Y → Bool → X) (S : Finset Y) (p : J × (Y → Bool)) :
    X ⊕ ↥S → A :=
  Sum.elim (F p.1) (fun y => F p.1 (u y.val (p.2 y.val)))

def inject [DecidableEq Y] (S : Finset Y) (y : Y) : X ⊕ ↥(insert y S) → Option (X ⊕ ↥S)
  | inl i => some (inl i)
  | inr j => if t : j.val ∈ S then some (inr ⟨j.val,t⟩) else none

lemma inject_one [DecidableEq Y] (S : Finset Y) (y : Y) :
    Function.Injective (inject (X:=X) S y) := by
  rintro (a|⟨a,ha⟩) (b|⟨b,hb⟩) h <;> simp only [inject] at h
  · exact congrArg inl (Sum.inl.inj (Option.some.inj h))
  · split at h <;> simp at h
  · split at h <;> simp at h
  split at h <;> split at h <;> try contradiction
  · simp at h;exact congrArg inr (Subtype.ext h)
  rename_i na nb
  simp only [mem_insert] at ha hb
  exact congrArg inr (Subtype.ext ((ha.resolve_right na).trans (hb.resolve_right nb).symm))

lemma Circuit.part [Fintype X] (c : Circuit T F k) (u : Y → Bool → X) (S : Finset Y) :
    Circuit T (Hard.part F u S) (k+S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.add_zero]
    let m : X ⊕ ↥(∅ : Finset Y) → X := Sum.elim id (fun j => False.elim (notMem_empty _ j.property))
    have inj : Function.Injective m := by
      rintro (a|⟨a,h⟩) (b|⟨b,t⟩) e
      · exact congrArg inl e
      · exact (notMem_empty _ t).elim
      all_goals exact (notMem_empty _ h).elim
    refine c.change m inj (fun p => ⟨p.1,?_⟩) (fun q => ⟨(q,fun _ => false),?_⟩) <;>
      rintro (i|⟨i,h⟩)
    all_goals first | rfl | exact (notMem_empty _ h).elim
  | @insert y S ne ih =>
    rw [card_insert_of_notMem ne,← Nat.add_assoc]
    refine (ih.pick (fun b => inl (u y b))).change (inject S y) (inject_one _ _) ?_ ?_
    · intro p
      refine ⟨(p,p.2 y),?_⟩
      rintro (i|⟨i,h⟩)
      · rfl
      simp only [Hard.part,Sum.elim_inr,step,inject]
      split
      · rfl
      next no =>
        have eq := (mem_insert.mp h).resolve_right no
        subst i
        rfl
    rintro ⟨p,b⟩
    refine ⟨(p.1,fun i => if i = y then b else p.2 i),?_⟩
    rintro (i|⟨i,h⟩)
    · rfl
    simp only [Hard.part,Sum.elim_inr,step,inject]
    by_cases iy : i = y
    · subst i; simp [ne]
    have a := (mem_insert.mp h).resolve_left iy
    simp [a,iy]

lemma Circuit.add [Fintype X] [Fintype Y] (c : Circuit T F k) (u : Y → Bool → X) :
    Circuit T (layer F u) (k+Fintype.card Y) := by
  let m : X ⊕ Y → X ⊕ ↥(univ : Finset Y) :=
    Sum.elim inl (fun j => inr ⟨j,mem_univ _⟩)
  have inj : Function.Injective m := by
    rintro (a|a) (b|b) h <;> simp [m] at *
    all_goals assumption
  exact (c.part u univ).change m inj (fun p => ⟨p,by rintro (_|_) <;> rfl⟩)
    (fun p => ⟨p,by rintro (_|_) <;> rfl⟩)

end ReflectiveLevel.Hard
