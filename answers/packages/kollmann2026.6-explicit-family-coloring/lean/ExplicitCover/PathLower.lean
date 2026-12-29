module

public import ExplicitCover.PathUpper

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars
open Pairs

variable {T U V : Tree} {X Y A : Finset ℕ} {x y z n u v : ℕ} {o : Orientation}

variable {E : List Pick} {k : ℕ} {e f : Pick} {W : Finset ℕ}

def side (W : Finset ℕ) (e : Pick) :=
  if pin e.1 e.2 ∈ W then pin e.1 e.2 else pin e.2 e.1

def spare (e : Pick) := pin e.2 e.1

def Own (e : Pick) (x : ℕ) := x = pin e.1 e.2 ∨ x = pin e.2 e.1

lemma own_side (e : Pick) (W : Finset ℕ) : Own e (side W e) := by
  unfold Own side
  split <;> simp

lemma own_spare (e : Pick) : Own e (spare e) := .inr rfl

lemma Own.not_hub (h : Own e x) (u : ℕ) : x ≠ hub u := by
  rcases h with rfl|rfl <;> exact disjoint_pin _ _ _

lemma Own.unique (h : Own e x) (q : Own f x) (a : e.1 < e.2) (b : f.1 < f.2) : e = f := by
  apply Prod.ext <;> rcases h with rfl|rfl <;> rcases q with t|t <;> rw [pin_inj] at t <;> omega

lemma count_pins (h : ValidGraph (range n) E) (C : Finset Pick) (d : C ⊆ E.toFinset)
    (a : Pick → ℕ) (o : ∀ e, Own e (a e)) : (C.image a).card = C.card := by
  apply card_image_of_injOn
  intro e he f hf m
  exact (o e).unique (m ▸ o f) (h.2 _ (List.mem_toFinset.mp (d he))).2.2
    (h.2 _ (List.mem_toFinset.mp (d hf))).2.2

lemma remove_pins (h : ValidGraph (range n) E) (W : Finset ℕ) (m : W.card ≤ k + E.length)
    (a : ∀ e ∈ E, (hub e.1 ∈ W ∨ pin e.1 e.2 ∈ W) ∧
      (pin e.1 e.2 ∈ W ∨ pin e.2 e.1 ∈ W) ∧ (hub e.2 ∈ W ∨ pin e.2 e.1 ∈ W)) :
    VertexCover (range n) E k := by
  let U := (range n).filter fun i => hub i ∈ W
  let D := E.toFinset.filter fun e => hub e.1 ∉ W ∧ hub e.2 ∉ W
  have sd : D ⊆ E.toFinset := filter_subset _ _
  have selected : (U.image hub ∪ E.toFinset.image (side W)) ∪ D.image spare ⊆ W := by
    intro z hz
    rcases mem_union.mp hz with b|b
    · rcases mem_union.mp b with c|c
      · obtain ⟨i,e,rfl⟩ := mem_image.mp c
        exact (mem_filter.mp e).2
      obtain ⟨i,e,rfl⟩ := mem_image.mp c
      have f := (a i (List.mem_toFinset.mp e)).2.1
      rw [side]
      split <;> tauto
    obtain ⟨i,e,rfl⟩ := mem_image.mp b
    obtain ⟨z,_,r⟩ := mem_filter.mp e
    exact (a i (List.mem_toFinset.mp z)).2.2.resolve_left r
  have d₁ : Disjoint (U.image hub) (E.toFinset.image (side W)) := by
    apply disjoint_left.mpr
    intro z b c
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    obtain ⟨j,_,d⟩ := mem_image.mp c
    exact (own_side j W).not_hub _ d
  have d₂ : Disjoint (U.image hub ∪ E.toFinset.image (side W)) (D.image spare) := by
    apply disjoint_left.mpr
    intro z b c
    obtain ⟨j,r,rfl⟩ := mem_image.mp c
    rcases mem_union.mp b with b|b
    · obtain ⟨i,_,d⟩ := mem_image.mp b
      exact (own_spare j).not_hub _ d.symm
    obtain ⟨i,s,d⟩ := mem_image.mp b
    have hj := List.mem_toFinset.mp (sd r)
    have v := (h.2 j hj).2.2
    obtain rfl := (own_side i W).unique (d ▸ own_spare j)
      (h.2 _ (List.mem_toFinset.mp s)).2.2 v
    have t := (a _ hj).1.resolve_left (mem_filter.mp r).2.1
    rw [side,ite_eq_left t,spare,pin_inj] at d
    omega
  have bound := (card_le_card selected).trans m
  rw [card_union_of_disjoint d₂,card_union_of_disjoint d₁,
    card_image_of_injective U (show Function.Injective hub from fun _ _ e => hub_inj.mp e),
    count_pins h _ Subset.rfl _ (fun i => own_side i W),count_pins h _ sd _ own_spare,
    List.toFinset_card_of_nodup h.1] at bound
  refine ⟨U ∪ D.image Prod.fst,union_subset (filter_subset ..) ?_,
    (card_union_le ..).trans ?_,?_⟩
  · intro x hx
    obtain ⟨i,b,rfl⟩ := mem_image.mp hx
    exact (h.2 i (List.mem_toFinset.mp (sd b))).1
  · have z := card_image_le (s := D) (f := Prod.fst)
    omega
  intro i hi
  obtain ⟨l,r,_⟩ := h.2 i hi
  by_cases e : hub i.1 ∈ W
  · exact .inl (mem_union_left _ (mem_filter.mpr ⟨l,e⟩))
  by_cases f : hub i.2 ∈ W
  · exact .inr (mem_union_left _ (mem_filter.mpr ⟨r,f⟩))
  exact .inl (mem_union_right _ (mem_image_of_mem Prod.fst
    (mem_filter.mpr ⟨List.mem_toFinset.mpr hi,e,f⟩)))

end Stars

end ExplicitCover
