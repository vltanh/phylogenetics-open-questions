module

public import TemporalRefinement.Lanes
public import TemporalRefinement.Rows

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem up.refl (P : Profile) (x : ℕ) : up P x x := fun _ _ _ _ hx => hx

theorem up.trans (h : up P x y) (h' : up P y z) : up P x z :=
  fun t ht C hc hx => h' t ht C hc (h t ht C hc hx)

theorem Reduced.anti (hr : Reduced P) (hx : x ∈ P.taxa) (hy : y ∈ P.taxa)
    (h : up P x y) (h' : up P y x) : x = y := by
  by_contra hn
  exact hr x y ⟨hx,hy,hn,fun t ht C hc => ⟨h t ht C hc,h' t ht C hc⟩⟩

theorem up_sig : up P x y ↔ sig P x ⊆ sig P y := by
  constructor
  · intro h C hc
    obtain ⟨hin,hxc⟩ := mem_filter.mp hc
    obtain ⟨t,ht,hc'⟩ := mem_biUnion.mp hin
    exact mem_filter.mpr ⟨hin,h _ ht _ hc' hxc⟩
  intro h t ht C hc hxc
  exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,ht,hc⟩,hxc⟩))).2

theorem up.level_le (h : up P x y) : level P x ≤ level P y := card_le_card (up_sig.mp h)

theorem up.level_lt (h : up P x y) (hr : Reduced P)
    (hx : x ∈ P.taxa) (hy : y ∈ P.taxa) (hn : x ≠ y) : level P x < level P y :=
  card_lt_card ⟨up_sig.mp h,fun h' => hn (hr.anti hx hy h (up_sig.mpr h'))⟩

theorem path.step (he : (x,y) ∈ E) : path E x y := Relation.ReflTransGen.single he

theorem path.refl (x : ℕ) : path E x x := Relation.ReflTransGen.refl

theorem path.trans (h : path E x y) (h' : path E y z) : path E x z :=
  Relation.ReflTransGen.trans h h'

theorem path.subset (h : path E x y) (he : E ⊆ F) : path F x y := by
  induction h with
  | refl => exact path.refl _
  | tail _ hh ih => exact path.trans ih (path.step (he hh))

theorem Tracks.sub (h : Tracks P E) (hf : F ⊆ E) : Tracks P F :=
  ⟨fun _ he => h.ends _ (hf he),fun _ he => h.forward _ (hf he),
    h.out.mono hf,h.inc.mono hf⟩

theorem Tracks.along (h : Tracks P E) (hp : path E x y) : up P x y := by
  induction hp with
  | refl => exact up.refl _ _
  | tail _ he ih => exact ih.trans (h.forward _ he).2

theorem Tracks.start (h : Tracks P E) (hp : path E x y) (hy : y ∈ P.taxa) : x ∈ P.taxa := by
  rcases Relation.ReflTransGen.cases_head hp with he | ⟨_,he,_⟩
  · exact he.symm ▸ hy
  exact (h.ends _ he).1

theorem Tracks.finish (h : Tracks P E) (hp : path E x y) (hx : x ∈ P.taxa) : y ∈ P.taxa := by
  rcases Relation.ReflTransGen.cases_tail hp with he | ⟨_,_,he⟩
  · exact he.symm ▸ hx
  exact (h.ends _ he).2

theorem Tracks.fork (h : Tracks P E) (p : path E x y) (q : path E x z) :
    path E y z ∨ path E z y := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl q
  | @head a b he hp ih =>
    rcases Relation.ReflTransGen.cases_head q with hh | ⟨c,hac,hc⟩
    · exact Or.inr (hh ▸ (path.step he).trans hp)
    have heq : b = c := congrArg Prod.snd (h.out he hac rfl)
    exact ih (heq.symm ▸ hc)

theorem Tracks.join (h : Tracks P E) (p : path E x z) (q : path E y z) :
    path E x y ∨ path E y x := by
  induction p with
  | refl => exact Or.inr q
  | @tail a b hp he ih =>
    rcases Relation.ReflTransGen.cases_tail q with hh | ⟨c,hc,hcb⟩
    · exact Or.inl (hh ▸ Relation.ReflTransGen.tail hp he)
    have heq : a = c := congrArg Prod.fst (h.inc he hcb rfl)
    exact ih (heq.symm ▸ hc)

theorem Tracks.between (h : Tracks P E) (hr : Reduced P) (hf : F ⊆ E)
    (p : path F x z) (q : path E x y) (r : path E y z) :
    path F x y ∧ path F y z := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    by_cases hz : z ∈ P.taxa
    · have he := hr.anti hz (h.finish q hz) (h.along q) (h.along r)
      rw [he]
      exact ⟨path.refl _,path.refl _⟩
    rcases Relation.ReflTransGen.cases_head q with he | ⟨a,ha,_⟩
    · rw [he]
      exact ⟨path.refl _,path.refl _⟩
    exact (hz (h.ends _ ha).1).elim
  | @head a b he hp ih =>
    rcases Relation.ReflTransGen.cases_head q with hh | ⟨c,hac,hc⟩
    · subst y
      exact ⟨path.refl _,(path.step he).trans hp⟩
    have heq : b = c := congrArg Prod.snd (h.out (hf he) hac rfl)
    obtain ⟨hb,hy⟩ := ih (heq.symm ▸ hc)
    exact ⟨(path.step he).trans hb,hy⟩

theorem path.cross (p : path E x y) (hx : x ∉ C) (hy : y ∈ C) :
    ∃ e ∈ E, breaks C e ∧ path E x e.1 ∧ path E e.2 y := by
  induction p with
  | refl => exact (hx hy).elim
  | @tail a b hp he ih =>
    by_cases ha : a ∈ C
    · obtain ⟨e,he',hb,hl,hr⟩ := ih ha
      exact ⟨_,he',hb,hl,hr.trans (path.step he)⟩
    exact ⟨(a,b),he,⟨ha,hy⟩,hp,path.refl _⟩

theorem end_silent (hs : x ∈ sinks P E) (p : path E x y) : x = y := by
  rcases Relation.ReflTransGen.cases_head p with he | ⟨z,hz,_⟩
  · exact he
  exact ((mem_sdiff.mp hs).2 (mem_image.mpr ⟨_,hz,rfl⟩)).elim

theorem Tracks.exists_sink (h : Tracks P E) (hr : Reduced P) (hx : x ∈ P.taxa) :
    ∃ y ∈ sinks P E, path E x y := by
  let A := P.taxa.filter fun y => path E x y
  obtain ⟨y,hy,hmax⟩ := exists_max_image A (level P)
    ⟨x,mem_filter.mpr ⟨hx,path.refl _⟩⟩
  obtain ⟨hy',hp⟩ := mem_filter.mp hy
  refine ⟨y,mem_sdiff.mpr ⟨hy',?_⟩,hp⟩
  intro hm
  obtain ⟨⟨a,b⟩,he,h0⟩ := mem_image.mp hm
  change a = y at h0
  subst a
  have hb := (h.ends _ he).2
  exact (not_le_of_gt ((h.forward _ he).2.level_lt hr hy' hb (h.forward _ he).1))
    (hmax _ (mem_filter.mpr ⟨hb,hp.trans (path.step he)⟩))

theorem Tracks.count_sinks (h : Tracks P E) :
    (sinks P E).card = P.taxa.card - E.card := by
  have hs : sources E ⊆ P.taxa := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (h.ends _ he).1
  rw [sinks,card_sdiff_of_subset hs,sources,card_image_of_injOn h.out]

end TemporalRefinement
