module

public import TemporalRefinement.Latest
public import TemporalRefinement.Detach

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


def clip (G : Graph) (F : Finset V) : Graph where
  vertices := G.vertices \ F
  arcs := G.arcs.filter fun e => e.2 ∉ F
  root := G.root

theorem clip_pre (hv : v ∉ F) : pre (clip G F).arcs v = pre G.arcs v := by
  ext w
  rw [incoming,incoming]
  exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,hv⟩⟩

theorem Base.clip_base (h : Base G) (hr : G.root ∉ F)
    (hclose : ∀ a b, a ∈ F → (a,b) ∈ G.arcs → b ∈ F) : Base (clip G F) := by
  refine ⟨?_,mem_sdiff.mpr ⟨h.root,hr⟩,(clip_pre hr).trans h.zero,?_⟩
  · rintro ⟨a,b⟩ he
    obtain ⟨h0,hb⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := h.ends h0
    exact ⟨mem_sdiff.mpr ⟨h1,fun ha => hb (hclose a b ha h0)⟩,mem_sdiff.mpr ⟨h2,hb⟩⟩
  intro v hv hn
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
  rw [clip_pre h2]
  exact h.pos v h1 hn

namespace Event

variable (g : Fits m G X q) (h : Event m G X q x r)
include g h

theorem separated (hn : r ≠ q x) : r ∉ X.image q :=
  g.internal (by rw [h.paid hn];exact singleton_nonempty _)

theorem split (hi : i ∈ X.erase x) : q i ≠ r := by
  by_cases hn : r = q x
  · exact fun he => (mem_erase.mp hi).1
      (g.inj (mem_erase.mp hi).2 h.label (he.trans hn))
  exact fun he => h.separated g hn (mem_image.mpr ⟨_,(mem_erase.mp hi).2,he⟩)

theorem peel : ∃ H p D, Fringe m G H X q p x D r := by
  let D := (X.erase x).filter fun i => ∃ v ∈ pre G.arcs r, post G.arcs v = {q i,r}
  have hD : D ⊆ X.erase x := filter_subset _ _
  have source (i : ℕ) (hi : i ∈ D) : ∃ v ∈ pre G.arcs r, post G.arcs v = {q i,r} :=
    (mem_filter.mp hi).2
  choose! f hf hf' using source
  let p (i : ℕ) := if i ∈ D then f i else q i
  have stem (i : ℕ) (hi : i ∈ D) : p i ∈ pre G.arcs r := by
    rw [show p i = f i from ite_eq_left hi]
    exact hf i hi
  have outlets (i : ℕ) (hi : i ∈ D) : post G.arcs (p i) = {q i,r} := by
    rw [show p i = f i from ite_eq_left hi]
    exact hf' i hi
  have origin (i : ℕ) (hi : i ∈ D) : pre G.arcs (q i) = {p i} :=
    g.unique_input (mem_erase.mp (hD hi)).2 (outgoing.mp
      (show q i ∈ post G.arcs (p i) by rw [outlets i hi];exact mem_insert_self _ _))
  have lhs : pre G.arcs r = D.image p := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨i,hi,he⟩ := h.side v hv
      have hi' : i ∈ D := mem_filter.mpr ⟨hi,_,hv,he⟩
      have hm : v ∈ pre G.arcs (q i) := incoming.mpr (outgoing.mp
        (show q i ∈ post G.arcs v by rw [he];exact mem_insert_self _ _))
      rw [origin i hi',mem_singleton] at hm
      exact mem_image.mpr ⟨_,hi',hm.symm⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact stem i hi
  have ne : D.Nonempty := by
    have hh := card_pos.mp h.size
    rw [lhs] at hh
    exact image_nonempty.mp hh
  have ports (i : ℕ) (hi : i ∈ D) : p i ∉ X.image q := by
    apply g.internal
    rw [outlets i hi]
    exact insert_nonempty _ _
  have pinj : Set.InjOn p (X.erase x) := by
    intro i hi j hj hij
    by_cases hi' : i ∈ D
    · by_cases hj' : j ∈ D
      · have hout := outlets i hi'
        rw [hij,outlets j hj'] at hout
        have hq : q i ∈ ({q j,r} : Finset V) := hout.symm ▸ mem_insert_self _ _
        exact g.inj (mem_erase.mp hi).2 (mem_erase.mp hj).2
          ((mem_insert.mp hq).resolve_right (fun he => h.split g hi (mem_singleton.mp he)))
      exact (ports i hi' (mem_image.mpr ⟨j,(mem_erase.mp hj).2,
        (show q j = p j from (ite_eq_right hj').symm).trans hij.symm⟩)).elim
    have hei : p i = q i := ite_eq_right hi'
    rw [hei] at hij
    by_cases hj' : j ∈ D
    · exact (ports j hj' (mem_image.mpr ⟨i,(mem_erase.mp hi).2,hij⟩)).elim
    rw [show p j = q j from ite_eq_right hj'] at hij
    exact g.inj (mem_erase.mp hi).2 (mem_erase.mp hj).2 hij
  have size : (pre G.arcs r).card = D.card := by
    rw [lhs,card_image_of_injOn]
    exact fun _ hi _ hj he => pinj (hD hi) (hD hj) he
  let F := rim q D x r
  have sub : F ⊆ G.vertices := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact h.present
    rcases mem_insert.mp hv with rfl | hv
    · exact g.point _ h.label
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact g.point _ (mem_erase.mp (hD hd)).2
  have away : G.root ∉ F := by
    intro hr
    have hroot : G.root ≠ r := by
      intro he
      have hz := h.size
      rw [← he,g.zero,card_empty] at hz
      omega
    rcases mem_insert.mp ((mem_insert.mp hr).resolve_left hroot) with he | hi
    · have hh := h.tail (fun hn => hroot (he.trans hn.symm))
      rw [← he,g.zero] at hh
      exact ne_empty_iff_nonempty.mpr (singleton_nonempty _) hh.symm
    obtain ⟨d,hd,he⟩ := mem_image.mp hi
    have hh := origin d hd
    rw [he,g.zero] at hh
    exact ne_empty_iff_nonempty.mpr (singleton_nonempty _) hh.symm
  have closed (a b : V) (ha : a ∈ F) (he : (a,b) ∈ G.arcs) : b ∈ F := by
    rcases mem_insert.mp ha with heq | ha
    · subst a
      by_cases hn : r = q x
      · exact (g.extinct h.label (hn ▸ he)).elim
      have hb := outgoing.mpr he
      rw [h.paid hn,mem_singleton] at hb
      exact mem_insert_of_mem (mem_insert.mpr (Or.inl hb))
    rcases mem_insert.mp ha with heq | hq
    · exact (g.extinct h.label (heq ▸ he)).elim
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact (g.extinct (mem_erase.mp (hD hd)).2 he).elim
  have live (i : ℕ) (hi : i ∈ X.erase x) : p i ∈ (clip G F).vertices := by
    apply mem_sdiff.mpr
    by_cases hd : i ∈ D
    · have hpr := incoming.mp (stem i hd)
      refine ⟨(g.ends hpr).1,?_⟩
      intro hv
      rcases mem_insert.mp hv with he | hv
      · exact g.no_loop (he ▸ hpr)
      rcases mem_insert.mp hv with he | hv
      · exact ports _ hd (mem_image.mpr ⟨_,h.label,he.symm⟩)
      obtain ⟨j,hj,he⟩ := mem_image.mp hv
      exact ports _ hd (mem_image.mpr ⟨_,(mem_erase.mp (hD hj)).2,he⟩)
    rw [show p i = q i from ite_eq_right hd]
    obtain ⟨hne,hin⟩ := mem_erase.mp hi
    refine ⟨g.point _ hin,?_⟩
    intro hv
    rcases mem_insert.mp ((mem_insert.mp hv).resolve_left (h.split g hi)) with he | he
    · exact hne (g.inj hin h.label he)
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    exact hd (g.inj (mem_erase.mp (hD hj)).2 hin he ▸ hj)
  refine ⟨clip G F,p,D,g.toBase,g.toBase.clip_base away closed,rfl,?_,?_,h.label,hD,ne,
    fun hb => size ▸ h.cap hb,by rw [h.sign,size],fun hn => h.separated g hn,g.inj,pinj,
    fun i _ hi => (show p i = q i from ite_eq_right hi).symm,live,
    fun _ hv => (clip_pre (mem_sdiff.mp hv).2).symm,?_,origin,lhs,h.tail⟩
  · exact (sdiff_union_of_subset sub).symm
  · exact sdiff_disjoint
  intro d hd
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨he,hv'⟩ := mem_filter.mp (outgoing.mp hv)
  have he' := outgoing.mpr he
  rw [outlets d hd] at he'
  rcases mem_insert.mp he' with heq | heq
  · exact hv' (mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨_,hd,heq.symm⟩)))
  exact hv' (mem_insert.mpr (Or.inl (mem_singleton.mp heq)))

end Event

end TemporalRefinement
