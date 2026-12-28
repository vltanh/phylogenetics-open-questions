module

public import CoupledClusters.Pack

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row} {C D : Finset ℕ}
variable {i j k c d x : ℕ} {a b z : V} {U S B : Finset V} {F G : Family}

def trunks (X : Finset ℕ) (t : Row) := insert X t
def nodes (X : Finset ℕ) (t : Row) := trunks X t ∪ X.image (fun a => {a})
def twigs (X : Finset ℕ) (t : Row) (D : Finset ℕ) :=
  (nodes X t).filter fun E => E ⊂ D ∧ ∀ B ∈ nodes X t, E ⊆ B → B ⊂ D → B = E
def fans (X : Finset ℕ) (t : Row) :=
  (trunks X t).filter fun D => 3 ≤ (twigs X t D).card
def extra (X : Finset ℕ) (t : Row) :=
  (fans X t).biUnion fun D => (twigs X t D).powerset.image fun W => W.biUnion id

structure RowOK (X : Finset ℕ) (t : Row) : Prop where
  big : 2 ≤ X.card
  proper : ∀ C ∈ t, C ⊆ X ∧ 2 ≤ C.card ∧ C ≠ X
  nested : ∀ C ∈ t, ∀ D ∈ t, Laminar C D

variable {X E : Finset ℕ}

lemma RowOK.trunk (h : RowOK X t) (m : D ∈ trunks X t) : D ⊆ X ∧ 2 ≤ D.card := by
  rcases mem_insert.mp m with rfl|m
  · exact ⟨Subset.rfl,h.big⟩
  exact ⟨(h.proper _ m).1,(h.proper _ m).2.1⟩

lemma RowOK.compat (h : RowOK X t) (m : D ∈ trunks X t) (n : E ∈ trunks X t) :
    Laminar D E := by
  rcases mem_insert.mp m with e|d
  · exact Or.inr (Or.inr (e.symm ▸ (h.trunk n).1))
  rcases mem_insert.mp n with e|b
  · exact Or.inr (Or.inl (e.symm ▸ (h.trunk m).1))
  exact h.nested _ d _ b

lemma RowOK.pos (h : RowOK X t) (m : D ∈ nodes X t) : D.Nonempty := by
  rcases mem_union.mp m with d|d
  · exact card_pos.mp (lt_of_lt_of_le (by decide) (h.trunk d).2)
  obtain ⟨x,_,rfl⟩ := mem_image.mp d
  exact singleton_nonempty _

lemma RowOK.twig_covers (h : RowOK X t) (m : D ∈ trunks X t) (hx : x ∈ D) :
    ∃ E ∈ twigs X t D, x ∈ E := by
  let pool := (nodes X t).filter fun E => E ⊂ D ∧ x ∈ E
  have size := (h.trunk m).2
  have lt : ({x} : Finset ℕ) ⊂ D := Finset.ssubset_iff_subset_ne.mpr
    ⟨singleton_subset_iff.mpr hx,fun e => by rw [← e,card_singleton] at size; omega⟩
  have valid : {x} ∈ pool := mem_filter.mpr
    ⟨mem_union_right _ (mem_image_of_mem _ ((h.trunk m).1 hx)),lt,mem_singleton_self _⟩
  obtain ⟨E,w,max⟩ := exists_max_image pool card ⟨_,valid⟩
  obtain ⟨e,r,k⟩ := mem_filter.mp w
  refine ⟨E,mem_filter.mpr ⟨e,r,?_⟩,k⟩
  intro B hb le strict
  exact (eq_of_subset_of_card_le le (max B (mem_filter.mpr ⟨hb,strict,le k⟩))).symm

lemma RowOK.min_twigs (h : RowOK X t) (m : D ∈ trunks X t) : 2 ≤ (twigs X t D).card := by
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide) (h.trunk m).2)
  obtain ⟨C,hc,k⟩ := h.twig_covers m hx
  obtain ⟨y,hy,no⟩ := exists_of_ssubset (mem_filter.mp hc).2.1
  obtain ⟨E,he,w⟩ := h.twig_covers m hy
  exact one_lt_card.mpr ⟨C,hc,E,he,fun e => no (e.symm ▸ w)⟩

lemma RowOK.once (h : RowOK X t) (m : D ∈ trunks X t) (n : E ∈ trunks X t)
    (a : C ∈ twigs X t D) (b : C ∈ twigs X t E) : D = E := by
  obtain ⟨x,hx⟩ := h.pos (mem_filter.mp a).1
  have test {D E} (n : E ∈ trunks X t) (a : C ∈ twigs X t D) (b : C ∈ twigs X t E)
      (incl : E ⊆ D) : D = E := by
    by_contra no
    have lt := (mem_filter.mp b).2.1
    have eq := (mem_filter.mp a).2.2 E (mem_union_left _ n) lt.1
      (Finset.ssubset_iff_subset_ne.mpr ⟨incl,Ne.symm no⟩)
    exact lt.2 eq.subset
  rcases h.compat m n with d|le|le
  · exact (disjoint_left.mp d ((mem_filter.mp a).2.1.1 hx) ((mem_filter.mp b).2.1.1 hx)).elim
  · exact (test m b a le).symm
  exact test n a b le

lemma RowOK.edge_bound (h : RowOK X t) :
    ∑ C ∈ trunks X t, (twigs X t C).card ≤ t.card + X.card := by
  have dis : (↑(trunks X t) : Set (Finset ℕ)).PairwiseDisjoint (twigs X t) := by
    intro D m E n ne
    exact disjoint_left.mpr fun _ a b => ne (h.once m n a b)
  rw [← card_biUnion dis]
  have sub : (trunks X t).biUnion (twigs X t) ⊆ (nodes X t).erase X := by
    intro D hd
    obtain ⟨C,m,w⟩ := mem_biUnion.mp hd
    obtain ⟨b,lt,_⟩ := mem_filter.mp w
    exact mem_erase.mpr ⟨fun e => lt.2 ((h.trunk m).1.trans e.symm.subset),b⟩
  apply le_trans (card_le_card sub)
  rw [card_erase_of_mem (show X ∈ nodes X t from mem_union_left _ (mem_insert_self _ _))]
  have le : (nodes X t).card ≤ t.card + 1 + X.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_insert_le _ _) card_image_le)
  omega

lemma RowOK.arity (h : RowOK X t) :
    (fans X t).card ≤ X.card - 2 - t.card ∧
      ∀ D ∈ trunks X t, (twigs X t D).card ≤ X.card - 2 - t.card + 2 := by
  let d := fun C => (twigs X t C).card - 2
  have cap : ∑ C ∈ trunks X t, d C ≤ X.card - 2 - t.card := by
    have eq : ∑ C ∈ trunks X t, (d C + 2) = ∑ C ∈ trunks X t, (twigs X t C).card :=
      sum_congr rfl (fun C m => Nat.sub_add_cancel (h.min_twigs m))
    have no : X ∉ t := fun e => (h.proper _ e).2.2 rfl
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
      show (trunks X t).card = t.card + 1 from card_insert_of_notMem no] at eq
    have edge := h.edge_bound
    omega
  constructor
  · calc
      _ = ∑ _C ∈ fans X t, 1 := by simp
      _ ≤ ∑ C ∈ fans X t, d C := by
        apply sum_le_sum
        intro C m
        have b : 3 ≤ (twigs X t C).card := (mem_filter.mp m).2
        dsimp [d]
        omega
      _ ≤ ∑ C ∈ trunks X t, d C := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := cap
  intro D m
  have le := (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) m).trans cap
  dsimp [d] at le
  omega

lemma RowOK.extra_bound (h : RowOK X t) :
    (extra X t).card ≤ (X.card - 2 - t.card) * 2 ^ (X.card - 2 - t.card + 2) := by
  apply le_trans _ (Nat.mul_le_mul_right _ h.arity.1)
  apply card_biUnion_le_card_mul
  intro D m
  apply le_trans card_image_le
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (h.arity.2 _ (mem_filter.mp m).1)

lemma RowOK.insert_refinement {u : Row} (h : RowOK X t) (g : RowOK X u) (inc : t ⊆ u)
    (hc : C ∈ u) (no : C ∉ t) : C ∈ extra X t := by
  obtain ⟨incl,big,nt⟩ := g.proper C hc
  let R := (trunks X t).filter fun D => C ⊆ D
  obtain ⟨D,m,min⟩ := exists_min_image R card
    ⟨X,mem_filter.mpr ⟨mem_insert_self _ _,incl⟩⟩
  obtain ⟨hd,sub⟩ := mem_filter.mp m
  have neq : C ≠ D := by
    intro e
    rcases mem_insert.mp hd with q|q
    · exact nt (e.trans q)
    exact no (e.symm ▸ q)
  have notNode : C ∉ nodes X t := by
    intro e
    rcases mem_union.mp e with q|q
    · exact (mem_insert.mp q).elim nt no
    obtain ⟨_,_,rfl⟩ := mem_image.mp q
    rw [card_singleton] at big
    omega
  have small {E} (me : E ∈ twigs X t D) (hit : ¬Disjoint C E) : E ⊆ C := by
    obtain ⟨a,lt,_⟩ := mem_filter.mp me
    rcases mem_union.mp a with a|a
    · have eu : E ∈ trunks X u := insert_subset_insert X inc a
      have comp := g.compat (mem_insert_of_mem hc) eu
      exact (comp.resolve_left hit).resolve_left (fun k =>
        not_le_of_gt (card_lt_card lt) (min E (mem_filter.mpr ⟨a,k⟩)))
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    exact singleton_subset_iff.mpr (by_contra fun e => hit (disjoint_singleton_right.mpr e))
  let B := (twigs X t D).filter fun E => E ⊆ C
  have eq : B.biUnion id = C := by
    refine Subset.antisymm (biUnion_subset.mpr (fun _ m => (mem_filter.mp m).2)) ?_
    intro x hx
    obtain ⟨E,he,m⟩ := h.twig_covers hd (sub hx)
    exact mem_biUnion.mpr ⟨E,mem_filter.mpr ⟨he,small he (fun k => disjoint_left.mp k hx m)⟩,m⟩
  have lt : B ⊂ twigs X t D := by
    obtain ⟨x,hx,k⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩)
    obtain ⟨E,he,m⟩ := h.twig_covers hd hx
    exact ⟨filter_subset _ _,fun b => k ((mem_filter.mp (b he)).2 m)⟩
  have two : 2 ≤ B.card := by
    by_contra! le
    rcases B.eq_empty_or_nonempty with empty|pos
    · rw [empty,biUnion_empty] at eq
      rw [← eq,card_empty] at big
      omega
    obtain ⟨E,e⟩ := card_eq_one.mp (Nat.le_antisymm (Nat.le_of_lt_succ le) (card_pos.mpr pos))
    have node := (mem_filter.mp (lt.1 (show E ∈ B from e.symm ▸ mem_singleton_self E))).1
    rw [e,singleton_biUnion] at eq
    exact notNode (eq ▸ node)
  have three : 3 ≤ (twigs X t D).card := by have := card_lt_card lt; omega
  exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hd,three⟩, mem_image.mpr ⟨B,mem_powerset.mpr lt.1,eq⟩⟩

/-- `thm:fan` The number of possible binary completions is bounded by the clade deficit. -/
theorem Proof.options_bound {P : Profile} {t : Row} (hp : good P) (m : t ∈ P.rows) :
    let d := P.taxa.card - 2 - t.card
    (options P t).card ≤ 2 ^ (d * 2 ^ (d+2)) := by
  by_cases big : 2 ≤ P.taxa.card
  · have h : RowOK P.taxa t := ⟨big,(hp.2.2 t m).1,(hp.2.2 t m).2⟩
    have sub : options P t ⊆
        (extra P.taxa t).powerset.image (fun u => t ∪ u) := by
      intro u hu
      obtain ⟨_,inc,_,g⟩ := mem_filter.mp hu
      have v := g.2.2 u (mem_insert_self _ _)
      have row : RowOK P.taxa u := ⟨big,v.1,v.2⟩
      refine mem_image.mpr ⟨u \ t,mem_powerset.mpr ?_,union_sdiff_of_subset inc⟩
      intro C hc
      exact h.insert_refinement row inc (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) h.extra_bound
  have sub : options P t ⊆ {∅} := by
    intro u hu
    have c : u.card = P.taxa.card - 2 := (mem_filter.mp hu).2.2.1
    exact mem_singleton.mpr (card_eq_zero.mp (by omega))
  exact (card_le_card sub).trans (by simp [Nat.sub_eq_zero_of_le (le_of_not_ge big)])

end
end CoupledClustersChallenge
