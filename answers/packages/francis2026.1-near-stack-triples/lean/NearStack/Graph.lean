module

public import NearStack.Defs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

lemma tail_node (e : rel N.arcs u v) : u ∈ N.nodes :=
  mem_insert_of_mem <| mem_union_left _ <| mem_image.mpr ⟨(u,v),e,rfl⟩

lemma head_node (e : rel N.arcs u v) : v ∈ N.nodes :=
  mem_insert_of_mem <| mem_union_right _ <| mem_image.mpr ⟨(u,v),e,rfl⟩

lemma in_pos (e : rel N.arcs u v) : 0 < N.inDegree v :=
  card_pos.mpr ⟨(u,v),mem_filter.mpr ⟨e,rfl⟩⟩

lemma out_pos (e : rel N.arcs u v) : 0 < N.outDegree u :=
  card_pos.mpr ⟨(u,v),mem_filter.mpr ⟨e,rfl⟩⟩

lemma head_nonroot (hN : N.Normal) (e : rel N.arcs u v) : v ≠ N.root := by
  rintro rfl
  exact (in_pos e).ne' hN.1

lemma no_leaf_edge (h : x ∈ N.leaves) (e : rel N.arcs x y) : False :=
  (out_pos e).ne' (mem_filter.mp h).2

lemma leaf_last (h : x ∈ N.leaves) (t : ReflTransGen (rel N.arcs) x y) : x = y := by
  obtain h | ⟨_,e,_⟩ := t.cases_head
  · exact h
  · exact (no_leaf_edge ‹x ∈ N.leaves› e).elim

lemma leaf_in (hN : N.Normal) (h : x ∈ N.leaves) (hne : x ≠ N.root) :
    N.inDegree x = 1 := by
  obtain ⟨hx,h0⟩ := mem_filter.mp h
  rcases hN.2.2.2.1 _ hx hne with H | H
  · exact H.1
  · omega

lemma no_cycle (hN : N.Normal) (e : rel N.arcs x y)
    (p : ReflTransGen (rel N.arcs) y x) : False := by
  apply hN.2.2.1 x
  suffices ∀ z, ReflTransGen (rel N.arcs) y z → TransGen (rel N.arcs) x z from this x p
  intro z h
  induction h with
  | refl => exact .single e
  | tail _ k ih => exact ih.tail k

lemma depth_induction (hN : N.Normal) (P : ℤ → Prop)
    (step : ∀ x ∈ N.nodes, (∀ y, rel N.arcs y x → P y) → P x)
    (x : ℤ) (hx : x ∈ N.nodes) : P x := by
  let R : ↥N.nodes → ↥N.nodes → Prop := fun a b => TransGen (rel N.arcs) a.1 b.1
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans h k⟩
  let : Std.Irrefl R := ⟨fun a => hN.2.2.1 a⟩
  exact (Finite.wellFounded_of_trans_of_irrefl R).induction (C := fun u => P u.1)
    ⟨x,hx⟩ fun u ih => step _ u.2 fun y e => ih ⟨y,tail_node e⟩ (.single e)

lemma height_induction (hN : N.Normal) (P : ℤ → Prop)
    (step : ∀ x ∈ N.nodes, (∀ y, rel N.arcs x y → P y) → P x)
    (x : ℤ) (hx : x ∈ N.nodes) : P x := by
  let R : ↥N.nodes → ↥N.nodes → Prop := fun a b => TransGen (rel N.arcs) b.1 a.1
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans k h⟩
  let : Std.Irrefl R := ⟨fun a => hN.2.2.1 a⟩
  exact (Finite.wellFounded_of_trans_of_irrefl R).induction (C := fun u => P u.1)
    ⟨x,hx⟩ fun u ih => step _ u.2 fun y e => ih ⟨y,head_node e⟩ (.single e)

lemma predecessor (hN : N.Normal) (hx : x ∈ N.nodes) (hne : x ≠ N.root) :
    ∃ y, rel N.arcs y x := by
  have h : 0 < N.inDegree x := by
    have := hN.2.2.2.1 _ hx hne
    omega
  obtain ⟨⟨y,z⟩,e⟩ := card_pos.mp h
  obtain ⟨ey,rfl : z = x⟩ := mem_filter.mp e
  exact ⟨y,ey⟩

lemma parent_eq {C : Finset Arc} (h : (C.filter fun e => e.2 = v).card = 1)
    (e : rel C u v) (f : rel C w v) : u = w := by
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have a : (u,v) ∈ C.filter fun e => e.2 = v := mem_filter.mpr ⟨e,rfl⟩
  have b : (w,v) ∈ C.filter fun e => e.2 = v := mem_filter.mpr ⟨f,rfl⟩
  rw [hz,mem_singleton] at a b
  exact congrArg Prod.fst (a.trans b.symm)

lemma two_options {α : Type} [DecidableEq α] {T : Finset α} {x y z : α} (h : T.card = 2)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hz : z ∈ T) : z = x ∨ z = y := by
  have ee : T = {x,y} := (eq_of_subset_of_card_le (by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption : ({x,y} : Finset α) ⊆ T)
    (by simp [h,hne])).symm
  simpa [ee] using hz

lemma binary_parents (h : N.inDegree r = 2) (ep : rel N.arcs p r) (eg : rel N.arcs g r)
    (hne : p ≠ g) (e : rel N.arcs u r) : u = p ∨ u = g := by
  simpa using two_options (x:=(p,r)) (y:=(g,r)) (z:=(u,r)) h (mem_filter.mpr ⟨ep,rfl⟩)
    (mem_filter.mpr ⟨eg,rfl⟩) (by simp [hne]) (mem_filter.mpr ⟨e,rfl⟩)

lemma binary_children (h : N.outDegree p = 2) (ea : rel N.arcs p a) (eb : rel N.arcs p b)
    (hne : a ≠ b) (e : rel N.arcs p x) : x = a ∨ x = b := by
  simpa using two_options (x:=(p,a)) (y:=(p,b)) (z:=(p,x)) h (mem_filter.mpr ⟨ea,rfl⟩)
    (mem_filter.mpr ⟨eb,rfl⟩) (by simp [hne]) (mem_filter.mpr ⟨e,rfl⟩)

lemma reach_lift {C D : Finset Arc} (h : C ⊆ D) (k : ReflTransGen (rel C) x y) :
    ReflTransGen (rel D) x y := ReflTransGen.mono (fun _ _ e => h e) _ _ k

lemma root_reachable (hN : N.Normal) (hx : x ∈ N.nodes) :
    ReflTransGen (rel N.arcs) N.root x := by
  refine depth_induction hN _ ?_ x hx
  intro v hv ih
  by_cases h : v = N.root
  · exact h ▸ .refl
  obtain ⟨y,e⟩ := predecessor hN hv h
  exact (ih y e).tail e

end NearStackProof
