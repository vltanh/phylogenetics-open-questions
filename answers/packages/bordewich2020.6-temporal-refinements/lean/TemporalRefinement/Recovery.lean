module

public import TemporalRefinement.Choices
public import TemporalRefinement.Rows

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


theorem erase_same (h : y ≠ x) (he : C.erase x = D.erase x)
    (hc : x ∈ C ↔ y ∈ C) (hd : x ∈ D ↔ y ∈ D) : C = D := by
  have same (z : ℕ) (hne : z ≠ x) : z ∈ C ↔ z ∈ D := by
    have hz : z ∈ C.erase x ↔ z ∈ D.erase x := by rw [he]
    rwa [mem_erase,mem_erase,and_iff_right hne,and_iff_right hne] at hz
  ext z
  by_cases hz : z = x
  · rw [hz,hc,hd]
    exact same y h
  exact same z hz

theorem silent (he : post G.arcs v = ∅) (hs : A ⊆ G.arcs) (hr : reaches A v w) :
    v = w := by
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨a,ha,_⟩
  · exact h
  have hmem := outgoing.mpr (hs ha)
  rw [he] at hmem
  exact (notMem_empty _ hmem).elim

theorem tiny (he : post G.arcs v = ∅) (hs : A ⊆ G.arcs) (hi : Set.InjOn q X) :
    (beneath A X q v).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro i j hii hjj
  obtain ⟨hix,hr⟩ := mem_filter.mp hii
  obtain ⟨hjx,hs'⟩ := mem_filter.mp hjj
  exact hi hix hjx ((silent he hs hr).symm.trans (silent he hs hs'))

namespace Fringe

variable (h : Fringe m G H X q p x D r)

include h


theorem old_ancestor (hs : switching G A) (hv : v ∈ G.vertices)
    (hm : 2 ≤ (beneath A X q v).card) : v ∈ H.vertices := by
  rcases h.part hv with ho | he | he | ⟨d,hd,rfl⟩
  · exact ho
  · obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hm
    have all (a : ℕ) (ha : a ∈ beneath A X q v) : a = x := by
      obtain ⟨ha',hr⟩ := mem_filter.mp ha
      apply h.leaf ha' h.live
      rcases Relation.ReflTransGen.cases_head hr with hh | ⟨w,hw,hw'⟩
      · by_cases hn : r = q x
        · exact hh.symm.trans (he.trans hn)
        exact (h.extra hn (mem_image.mpr ⟨_,ha',hh.symm.trans he⟩)).elim
      have hv' : v ∈ rim q D x r := mem_insert.mpr (Or.inl he)
      have hwq := (h.new_arrow hv' (hs.1 hw)).2.2
      rw [hwq] at hw'
      exact (silent h.end_x hs.1 hw').symm
    exact (hne ((all i hi).trans (all j hj).symm)).elim
  · rw [he] at hm
    have := tiny h.end_x hs.1 h.leaf
    omega
  have := tiny (h.end_d hd) hs.1 h.leaf
  omega

theorem old_labels (c : Together G H p r y A B) (hv : v ∈ H.vertices) :
    (beneath A X q v).erase x = beneath B (X.erase x) p v := by
  ext i
  simp only [beneath,mem_filter,mem_erase]
  constructor
  · rintro ⟨hne,hi,hs⟩
    exact ⟨⟨hne,hi⟩,(h.reaches_survivor c hv (mem_erase.mpr ⟨hne,hi⟩)).mp hs⟩
  rintro ⟨⟨hne,hi⟩,hs⟩
  exact ⟨hne,hi,(h.reaches_survivor c hv (mem_erase.mpr ⟨hne,hi⟩)).mpr hs⟩

theorem twin (c : Together G H p r y A B) (hy : y ∈ D) (hv : v ∈ H.vertices) :
    x ∈ beneath A X q v ↔ y ∈ beneath A X q v := by
  rw [beneath,mem_filter,mem_filter,and_iff_right h.live,and_iff_right (h.live_donor hy),
    h.reaches_new c hv hy,h.reaches_survivor c hv (h.inside hy)]

theorem smaller (c : Together G H p r y A B) (hy : y ∈ D) (ht : t ⊆ trees G A X q) :
    sib t x y ∧ prune X x t ⊆ trees H B (X.erase x) p := by
  constructor
  · intro C hc
    obtain ⟨h0,hsize,_⟩ := mem_filter.mp (ht hc)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h0
    exact h.twin c hy (h.old_ancestor c.1 hv hsize)
  intro E he
  obtain ⟨⟨C,hc,rfl⟩,h'⟩ := prune_mem.mp he
  obtain ⟨h0,hsize,_⟩ := mem_filter.mp (ht hc)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h0
  have ho := h.old_ancestor c.1 hv hsize
  exact mem_filter.mpr ⟨mem_image.mpr ⟨v,ho,(h.old_labels c ho).symm⟩,h'⟩

theorem recover (c : Together G H p r y A B) (hy : y ∈ D) (ht : RowOk X t)
    (hs : sib t x y) (hb : prune X x t ⊆ trees H B (X.erase x) p) :
    t ⊆ trees G A X q := by
  intro C hc
  obtain ⟨hcx,hsize,hne⟩ := ht.1 C hc
  have hny := (mem_erase.mp (h.inside hy)).1
  have hdiff : C.erase x ≠ X.erase x := fun eq => hne
    (erase_same hny eq (hs C hc) (iff_of_true h.live (h.live_donor hy)))
  have hw : ∃ v ∈ H.vertices, beneath B (X.erase x) p v = C.erase x := by
    by_cases he : 2 ≤ (C.erase x).card
    · exact mem_image.mp (mem_filter.mp
        (hb (prune_mem.mpr ⟨⟨C,hc,rfl⟩,he,hdiff⟩))).1
    have hx : x ∈ C := by
      by_contra hh
      rw [erase_eq_of_notMem hh] at he
      exact he hsize
    have hcy : y ∈ C.erase x := mem_erase.mpr ⟨hny,(hs C hc).mp hx⟩
    have hpy : y ∈ beneath B (X.erase x) p (p y) :=
      mem_filter.mpr ⟨h.inside hy,Relation.ReflTransGen.refl⟩
    have hsingle (A : Finset ℕ) (hy : y ∈ A) (hs : A.card ≤ 1) : A = {y} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy) (by rwa [card_singleton])).symm
    exact ⟨_,h.port hy,(hsingle _ hpy (tiny (h.origin _ hy) c.2.1.1 h.tag)).trans
      (hsingle _ hcy (by omega)).symm⟩
  obtain ⟨v,hv,he⟩ := hw
  refine mem_filter.mpr ⟨mem_image.mpr ⟨v,h.old_sub hv,?_⟩,hsize,hne⟩
  exact erase_same hny ((h.old_labels c hv).trans he) (h.twin c hy hv) (hs C hc)

theorem has_iff (ht : RowOk X t) : HasRow G X q t ↔
    (∃ y ∈ D, sib t x y) ∧ HasRow H (X.erase x) p (prune X x t) := by
  constructor
  · rintro ⟨A,ha,hA⟩
    obtain ⟨y,hy,B,hb⟩ := h.select ha
    obtain ⟨hs,hc⟩ := h.smaller hb hy hA
    exact ⟨⟨y,hy,hs⟩,B,hb.2.1,hc⟩
  rintro ⟨⟨y,hy,hs⟩,B,hb,hB⟩
  obtain ⟨A,ha⟩ := h.extend hb hy
  exact ⟨A,ha.1,h.recover ha hy ht hs hB⟩

end Fringe

end TemporalRefinement
