module

public import ConstrainedSearch.Splits

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

/-- `lem:cross` A crossing pair of splits cannot be displayed together. -/
theorem incompatible (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (x : Choice H) (p q : Pair V) (conflict : exclusive p q) :
    shows T p x → ¬shows T q x := by
  rintro ⟨u,h⟩ ⟨v,g⟩
  obtain ⟨a,b,c,d,ap,bp,cp,dp,aq,cq,bq,dq⟩ := conflict
  apply laminar N one T ok x u v
  rcases h with ⟨l,r⟩ | ⟨r,l⟩ <;> rcases g with ⟨m,n⟩ | ⟨n,m⟩
  · exact ⟨b,c,a,l bp,n b bq,m cq,r c cp,l ap,m aq⟩
  · exact ⟨a,d,b,l ap,m a aq,n dq,r d dp,l bp,n bq⟩
  · exact ⟨d,a,c,r dp,n d dq,m aq,l a ap,r cp,m cq⟩
  · exact ⟨c,b,d,r cp,m c cq,n bq,l b bp,r dp,n dq⟩

lemma forced_bit (f : Choice H → Prop) (x y : Choice H) (i j : Option H)
    (pos : ∀ z, (∀ h, i = some h → x h = z h) → f z)
    (neg : ∀ z, (∀ h, j = some h → y h = z h) → ¬f z) :
    ∃ h, ∀ z, f z ↔ z h = x h := by
  classical
  have key : ∃ h, i = some h ∧ j = some h ∧ x h ≠ y h := by
    by_contra fail
    let z : Choice H := fun h => if i = some h then x h else y h
    apply neg z _ (pos z (fun h e => by simp [z,e]))
    intro h e
    by_cases a : i = some h
    · have t : x h = y h := Classical.byContradiction fun u => fail ⟨h,a,e,u⟩
      simp [z,a,t]
    simp [z,a]
  obtain ⟨h,rfl,rfl,d⟩ := key
  refine ⟨h,fun z => ⟨?_,?_⟩⟩
  · intro g
    by_contra ne
    have eq : z h = y h := (Bool.eq_not_of_ne ne).trans (Bool.eq_not_of_ne d.symm).symm
    exact neg z (by simpa using eq.symm) g
  · intro e
    exact pos z (by simpa using e.symm)

/-- `thm:literal` A split event in a certified table is constant or a literal. -/
theorem one_switch (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) :
    (∀ x, shows T p x) ∨ (∀ x, ¬shows T p x) ∨
      ∃ h d, ∀ z, shows T p z ↔ z h = d := by
  classical
  by_cases t : ∀ x, shows T p x
  · exact .inl t
  by_cases f : ∀ x, ¬shows T p x
  · exact .inr (.inl f)
  push Not at f t
  obtain ⟨x,u,g⟩ := f
  obtain ⟨y,bad⟩ := t
  obtain ⟨q,e,v,k⟩ := crossing_witness N T ok bin root p tax a b y bad
  have pos : ∀ z, (∀ h, (T u).key = some h → x h = z h) → shows T p z := by
    intro z same
    exact ⟨u,by rw [← row_congr (T u) _ _ same]; exact g⟩
  have neg : ∀ z, (∀ h, (T v).key = some h → y h = z h) → ¬shows T p z := by
    intro z same hp
    apply incompatible N one T ok z p q e hp
    exact ⟨v,by rw [← row_congr (T v) _ _ same]; exact k⟩
  obtain ⟨h,hh⟩ := forced_bit _ _ _ _ _ pos neg
  exact .inr (.inr ⟨h,x h,hh⟩)

end ConstrainedSearch
