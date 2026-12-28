module

public import WangNetworkSpine.Defs

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}


lemma support_iff : i ∈ support M x ↔ x ∈ M.row i := by simp [support]

lemma union_iff : i ∈ componentUnion M C ↔ ∃ x ∈ C, x ∈ M.row i := by
  simp [componentUnion,support]

lemma sup_union (hx : x ∈ C) (M : Matrix n m) : support M x ⊆ componentUnion M C :=
  fun _ h => union_iff.mpr ⟨x,hx,support_iff.mp h⟩

lemma fibre_iff : i ∈ fibre M C R ↔ M.row i ∩ C = R := by simp [fibre]

lemma fibre_zero : i ∈ fibre M C ∅ ↔ i ∉ componentUnion M C := by
  rw [fibre_iff,union_iff]
  constructor
  · rintro h ⟨x,k,u⟩
    have : x ∈ M.row i ∩ C := mem_inter.mpr ⟨u,k⟩
    simp [h] at this
  intro h
  exact eq_empty_iff_forall_notMem.mpr fun x k =>
    h ⟨x,(mem_inter.mp k).2,(mem_inter.mp k).1⟩

lemma fibre_region (h : R ≠ ∅) : fibre M C R ⊆ componentUnion M C := by
  intro i k
  by_contra u
  exact h ((fibre_iff.mp k).symm.trans (fibre_iff.mp (fibre_zero.mpr u)))

lemma profile_mem (M : Matrix n m) (C : Sites m) (i : Fin n) :
    M.row i ∩ C ∈ projections M C := mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma profile_iff : R ∈ projections M C ↔ ∃ i, M.row i ∩ C = R := by simp [projections]

lemma fibres_iff : A ∈ fibres M C ↔
    ∃ R ∈ projections M C, R ≠ ∅ ∧ fibre M C R = A := by
  simp only [fibres, mem_image, mem_erase]
  grind

lemma fibres_in_union (h : A ∈ fibres M C) : A ⊆ componentUnion M C := by
  obtain ⟨_,_,k,rfl⟩ := fibres_iff.mp h
  exact fibre_region k

lemma fibre_same_or_disjoint {P Q : Sites m} :
    Disjoint (fibre M C P) (fibre M C Q) ∨ P = Q := by
  by_cases h : Disjoint (fibre M C P) (fibre M C Q)
  · exact Or.inl h
  obtain ⟨i,a,b⟩ := not_disjoint_iff.mp h
  exact Or.inr ((fibre_iff.mp a).symm.trans (fibre_iff.mp b))

lemma support_conflict {D : Labels n} (h : conflicts M x y)
    (u : support M x ⊆ D) (k : ¬ (support M y ∩ D).Nonempty ∨
      support M y ⊆ D ∨ D ⊆ support M y) : support M y ⊆ D := by
  obtain ⟨i,v⟩ := h.1
  obtain ⟨a,b⟩ := mem_inter.mp v
  exact k.resolve_left (not_not.mpr ⟨i,mem_inter.mpr ⟨b,u a⟩⟩) |>.resolve_right
    (fun d => h.2.1 (u.trans d))

lemma walk_contained (h : InsideWalk M C x y) (u : support M x ⊆ support M z)
    (k : ∀ a ∈ C, ¬ conflicts M a z) : support M y ⊆ support M z := by
  induction h with
  | stay => exact u
  | @next x a b _ d e ih =>
    have h : a ∈ C := by cases e <;> assumption
    apply ih (support_conflict d u _)
    specialize k a h
    unfold conflicts at k
    tauto

/-- `lem:off` A compatible outside support contains the component or has constant profile on it. -/
theorem Proof.off_component_support {n m : ℕ} (M : Matrix n m)
    (C : Sites m) (_hC : C.Nonempty)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, InsideWalk M C x y)
    (d : Fin m) (hcomp : ∀ x ∈ C, ¬ conflicts M x d) :
    componentUnion M C ⊆ support M d ∨
      ∃ p : Sites m, support M d ⊆ fibre M C p := by
  by_cases e : ∃ x ∈ C, support M x ⊆ support M d
  · obtain ⟨x,hx,hd⟩ := e
    left
    intro i h
    obtain ⟨y,hy,t⟩ := union_iff.mp h
    exact walk_contained (hconn x hx y hy) hd hcomp (support_iff.mpr t)
  right
  refine ⟨C.filter (fun x => support M d ⊆ support M x), ?_⟩
  intro i h
  rw [fibre_iff]
  ext x
  simp only [mem_inter,mem_filter]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨v,by
      by_contra d'
      exact hcomp x v ⟨⟨i,mem_inter.mpr ⟨support_iff.mpr u,h⟩⟩,fun l => e ⟨x,v,l⟩,d'⟩⟩
  · exact fun t => ⟨support_iff.mp (t.2 h),t.1⟩

lemma nontriv_iff : C ∈ nontrivial parts ↔ C ∈ parts ∧ 2 ≤ C.card := by simp [nontrivial]

lemma InsideWalk.neighbour (h : InsideWalk M C x y) (e : x ≠ y) :
    ∃ z ∈ C, conflicts M x z := by
  cases h with
  | stay => exact False.elim (e rfl)
  | next _ c d => exact ⟨_,by cases d <;> assumption,c⟩

lemma neighbour (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts)
    (h : x ∈ C) : ∃ y ∈ C, conflicts M x y := by
  obtain ⟨p,c⟩ := nontriv_iff.mp hc
  have e : ¬ C ⊆ {x} := by
    intro a
    have t := card_le_card a
    simp at t
    omega
  obtain ⟨y,g,v⟩ := not_subset.mp e
  exact ((hp.2.1 C p).2.1 x h y g).neighbour (by simpa [eq_comm] using v)

lemma pair_in (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts) :
    ∃ x ∈ C, ∃ y ∈ C, conflicts M x y := by
  obtain ⟨x,h⟩ := (hp.2.1 C (nontriv_iff.mp hc).1).1
  exact ⟨x,h,neighbour hp hc h⟩

lemma no_full (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts) (h : x ∈ C) :
    ¬ componentUnion M C ⊆ support M x := by
  intro c
  obtain ⟨y,g,e⟩ := neighbour hp hc h
  exact e.2.2 ((sup_union g M).trans c)

lemma union_varies (hp : ConflictPartition M parts) (hc : C ∈ nontrivial parts) (R : Sites m) :
    ¬ componentUnion M C ⊆ fibre M C R := by
  intro e
  obtain ⟨x,hx,y,_,h⟩ := pair_in hp hc
  obtain ⟨i,j⟩ := h.1
  have k := (mem_inter.mp j).1
  have t := fibre_iff.mp (e (sup_union hx M k))
  have a : x ∈ R := t ▸ mem_inter.mpr ⟨support_iff.mp k,hx⟩
  exact no_full hp hc hx fun w p => support_iff.mpr
    (mem_inter.mp (show x ∈ M.row w ∩ C from (fibre_iff.mp (e p)).symm ▸ a)).1

lemma components_compatible (hp : ConflictPartition M parts)
    (hc : C ∈ parts) (hd : D ∈ parts) (ne : C ≠ D)
    (hx : x ∈ C) (hy : y ∈ D) : ¬ conflicts M x y := by
  intro h
  exact disjoint_left.mp (hp.2.2 _ hc _ hd ne) ((hp.2.1 _ hc).2.2 x hx y h) hy

lemma InsideWalk.uniform (h : InsideWalk M C x y)
    (f : ∀ z ∈ C, ∃ p, support M z ⊆ fibre M D p)
    (endpt : support M x ⊆ fibre M D R) : support M y ⊆ fibre M D R := by
  induction h with
  | stay => exact endpt
  | @next x z y _ c w ih =>
    obtain ⟨p,t⟩ := f z (by cases w <;> assumption)
    obtain ⟨i,j⟩ := c.1
    obtain ⟨u,v⟩ := mem_inter.mp j
    have e := (fibre_iff.mp (t v)).symm.trans (fibre_iff.mp (endpt u))
    exact ih (e ▸ t)

lemma union_or_fibre (hp : ConflictPartition M parts)
    (hc : C ∈ parts) (hd : D ∈ parts) (ne : C ≠ D) :
    (∃ x ∈ C, componentUnion M D ⊆ support M x) ∨
    ∃ p, componentUnion M C ⊆ fibre M D p := by
  by_cases e : ∃ x ∈ C, componentUnion M D ⊆ support M x
  · exact Or.inl e
  right
  have hh := hp.2.1 D hd
  have f (x) (hx : x ∈ C) : ∃ p, support M x ⊆ fibre M D p :=
    (Proof.off_component_support M D hh.1 hh.2.1 x
      (fun _ hy => components_compatible hp hd hc ne.symm hy hx)).resolve_left (fun t => e ⟨x,hx,t⟩)
  obtain ⟨x,a⟩ := (hp.2.1 C hc).1
  obtain ⟨p,t⟩ := f x a
  refine ⟨p,?_⟩
  intro i s
  obtain ⟨y,b,w⟩ := union_iff.mp s
  exact ((hp.2.1 _ hc).2.1 x a y b).uniform f t (support_iff.mpr w)

def priority (M : Matrix n m) (C : Sites m) :=
  2 * (componentUnion M C).card + if C.card = 1 then 1 else 0

lemma below_union (hp : ConflictPartition M parts)
    (hc : C ∈ parts) (hd : D ∈ parts) (ne : C ≠ D)
    (le : priority M C ≤ priority M D) :
    ∃ p, componentUnion M C ⊆ fibre M D p := by
  rcases union_or_fibre hp hc hd ne with ⟨x,hx,t⟩|h
  · have z := t.trans (sup_union hx M)
    have c := card_le_card z
    unfold priority at le
    have e : componentUnion M C = componentUnion M D :=
      (eq_of_subset_of_card_le z (by split_ifs at le <;> omega)).symm
    rw [← e] at t
    have a : C.card = 1 := by
      have f : ¬ 2 ≤ C.card := fun y => no_full hp (nontriv_iff.mpr ⟨hc,y⟩) hx t
      have g := card_pos.mpr (hp.2.1 _ hc).1
      omega
    have b : D.card = 1 := by rw [a] at le;split_ifs at le <;> omega
    obtain ⟨y,rfl⟩ := card_eq_one.mp b
    rw [e]
    refine ⟨{y}, fun i k => fibre_iff.mpr ?_⟩
    have h : y ∈ M.row i := by simpa [union_iff] using k
    ext a
    by_cases d : a = y <;> simp [d,h]
  · exact h

def Region (M : Matrix n m) (C : Sites m) (A : Labels n) :=
  A = componentUnion M C ∨ A ∈ fibres M C

lemma Region.sub (h : Region M C A) : A ⊆ componentUnion M C :=
  h.elim (fun e => e.subset) fibres_in_union

lemma Region.nest (h : Region M C A) (k : Region M D B)
    (u : componentUnion M C ⊆ fibre M D R) :
    Disjoint A B ∨ A ⊆ B := by
  have a := h.sub.trans u
  rcases k with rfl|e
  · by_cases t : R = ∅
    · subst R
      exact Or.inl (disjoint_left.mpr fun _ h => fibre_zero.mp (a h))
    · exact Or.inr (a.trans (fibre_region t))
  obtain ⟨p,_,_,rfl⟩ := fibres_iff.mp e
  rcases fibre_same_or_disjoint (M := M) (C := D) (P := R) (Q := p) with g|rfl
  · exact Or.inl (disjoint_of_subset_left a g)
  · exact Or.inr a

lemma Region.compare (hp : ConflictPartition M parts) (hc : C ∈ parts) (hd : D ∈ parts)
    (h : Region M C A) (k : Region M D B) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  by_cases d : C = D
  · subst D
    rcases h with rfl|e
    · exact Or.inr (Or.inr k.sub)
    rcases k with rfl|f
    · exact Or.inr (Or.inl (fibres_in_union e))
    obtain ⟨p,_,_,rfl⟩ := fibres_iff.mp e
    obtain ⟨q,_,_,rfl⟩ := fibres_iff.mp f
    exact fibre_same_or_disjoint.imp id fun t => Or.inl (by rw [t])
  rcases le_total (priority M C) (priority M D) with a|a
  · obtain ⟨_,u⟩ := below_union hp hc hd d a
    exact (h.nest k u).imp id Or.inl
  · obtain ⟨_,u⟩ := below_union hp hd hc (Ne.symm d) a
    exact (k.nest h u).imp (fun x => x.symm) Or.inr

end
end WangNetworkSpineChallenge
