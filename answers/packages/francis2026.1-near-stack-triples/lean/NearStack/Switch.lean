module

public import NearStack.Graph

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

lemma switch_root (hN : N.Normal) (ha : N.Switching A) (hx : x ∈ N.nodes) :
    ReflTransGen (rel A) N.root x := by
  refine depth_induction hN _ ?_ x hx
  intro v hv ih
  by_cases h : v = N.root
  · exact h ▸ .refl
  by_cases hr : N.inDegree v = 2
  · have h1 := ha.2.2 v (mem_filter.mpr ⟨hv,hr⟩)
    obtain ⟨⟨y,z⟩,e⟩ := card_pos.mp (show 0 < _ from h1 ▸ Nat.zero_lt_one :
      0 < (A.filter fun e => e.2 = v).card)
    obtain ⟨ey,rfl : z = v⟩ := mem_filter.mp e
    exact (ih y (ha.1 ey)).tail ey
  obtain ⟨y,e⟩ := predecessor hN hv h
  exact (ih y e).tail (ha.2.1 (y,v) e hr)

lemma switch_parent (hN : N.Normal) (ha : N.Switching A)
    (h : rel A u x) (k : rel A v x) : u = v := by
  have e : rel N.arcs u x := ha.1 h
  rcases hN.2.2.2.1 _ (head_node e) (head_nonroot hN e) with hx | hx
  · exact parent_eq hx.1 e (ha.1 k)
  · exact parent_eq (ha.2.2 x (mem_filter.mpr ⟨head_node e,hx.1⟩)) h k

lemma switch_keep (ha : N.Switching A) (h : rel N.arcs u x)
    (hx : N.inDegree x = 1) : rel A u x :=
  ha.2.1 (u,x) h (show N.inDegree x ≠ 2 by omega)

lemma switch_choose (hN : N.Normal) (P : ℤ → ℤ → Prop)
    (h : ∀ x ∈ N.nodes, x ≠ N.root → ∃ p, rel N.arcs p x ∧ P p x) :
    ∃ A, N.Switching A ∧ ∀ p x, rel A p x → P p x := by
  classical
  have h' : ∀ x, ∃ p, x ∈ N.nodes → x ≠ N.root → rel N.arcs p x ∧ P p x := by
    intro x
    by_cases hx : x ∈ N.nodes ∧ x ≠ N.root
    · obtain ⟨p,hp⟩ := h x hx.1 hx.2
      exact ⟨p,fun _ _ => hp⟩
    exact ⟨0,fun hv hn => (hx ⟨hv,hn⟩).elim⟩
  choose f hf using h'
  let A := N.arcs.filter fun e => e.1 = f e.2
  refine ⟨A,⟨filter_subset _ _,?_,?_⟩,?_⟩
  · rintro ⟨p,x⟩ e hx
    have hv := head_node e
    have hn := head_nonroot hN e
    have h1 : N.inDegree x = 1 := (hN.2.2.2.1 _ hv hn).resolve_right (fun k => hx k.1) |>.1
    exact mem_filter.mpr ⟨e,parent_eq h1 e (hf x hv hn).1⟩
  · intro x hx
    obtain ⟨hv,hi⟩ := mem_filter.mp hx
    have hn : x ≠ N.root := by rintro rfl; have := hN.1; omega
    refine card_eq_one.mpr ⟨(f x,x),?_⟩
    ext ⟨p,y⟩
    simp only [A,mem_filter,mem_singleton,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2 ▸ h.1.2,h.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨⟨(hf _ hv hn).1,rfl⟩,rfl⟩⟩
  · intro p x e
    obtain ⟨ex, hp : p = f x⟩ := mem_filter.mp e
    exact hp.symm ▸ (hf x (head_node ex) (head_nonroot hN ex)).2

lemma switch_at (hN : N.Normal) (ha : N.Switching A) (e : rel N.arcs p r) :
    ∃ B, N.Switching B ∧ rel B p r ∧
      ∀ u v, v ≠ r → (rel B u v ↔ rel A u v) := by
  obtain ⟨B,hB,h⟩ := switch_choose hN (fun y z => if z = r then y = p else rel A y z) (by
    intro z hz hn
    by_cases hr : z = r
    · exact ⟨p,hr ▸ e,by simp [hr]⟩
    obtain ⟨y,_,ey⟩ := (switch_root hN ha hz).cases_tail.resolve_left hn
    exact ⟨y,ha.1 ey,by simpa [hr] using ey⟩)
  obtain ⟨y,_,ey⟩ := (switch_root hN hB (head_node e)).cases_tail.resolve_left (head_nonroot hN e)
  have hy : y = p := by simpa using h y r ey
  refine ⟨B,hB,hy ▸ ey,?_⟩
  intro u v hv
  refine ⟨fun ev => by simpa [hv] using h u v ev,?_⟩
  intro ev
  have e' : rel N.arcs u v := ha.1 ev
  obtain ⟨w,_,ew⟩ := (switch_root hN hB (head_node e')).cases_tail.resolve_left
    (head_nonroot hN e')
  have ew' : rel A w v := by simpa [hv] using h w v ew
  exact switch_parent hN ha ew' ev ▸ ew

lemma common_end (hN : N.Normal) (ha : N.Switching A)
    (h : ReflTransGen (rel A) u x) (k : ReflTransGen (rel A) v x) :
    ReflTransGen (rel A) u v ∨ ReflTransGen (rel A) v u := by
  induction h with
  | refl => exact Or.inr k
  | @tail a b h e ih =>
    rcases k.cases_tail with h' | ⟨p,hp,ep⟩
    · exact Or.inl (h' ▸ h.tail e)
    · exact ih (switch_parent hN ha ep e ▸ hp)

lemma bare_switch (hN : N.Normal) : ∃ A, N.Switching A := by
  obtain ⟨A,hA,_⟩ := switch_choose hN (fun _ _ => True) (fun x hx hn => by
    obtain ⟨p,hp⟩ := predecessor hN hx hn
    exact ⟨p,hp,trivial⟩)
  exact ⟨A,hA⟩

end NearStackProof
