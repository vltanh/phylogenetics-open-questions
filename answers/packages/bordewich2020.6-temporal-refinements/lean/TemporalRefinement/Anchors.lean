module

public import TemporalRefinement.Routes
public import TemporalRefinement.Construction

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

variable {G : Graph} {p : ℕ → V} {v w : V} {J : Finset Arc}


def internalNodes (G : Graph) := G.vertices.filter fun v => (post G.arcs v).Nonempty

theorem from_witness (hg : valid m G P.taxa) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hd : ∀ t ∈ P.rows, Displays G P.taxa t) : ∃ p, Supports m P G p := by
  have h := from_valid hg
  have hp (x : ℕ) (hx : x ∈ P.taxa) : ∃ v, pre G.arcs (.inl x) = {v} := by
    have hne : (Sum.inl x : V) ≠ G.root := fun he => h.internal (h.root_inside hn)
      (mem_image.mpr ⟨x,hx,he⟩)
    exact card_eq_one.mp (le_antisymm (h.tip_low hx) (h.pos _ (h.point x hx) hne))
  choose! p hp' using hp
  exact ⟨p,h,hr,hd,hp'⟩

theorem natural_mem : (x,y) ∈ naturalLinks P G p ↔
    (x ∈ ordinary P G p ∧ y ∈ ordinary P G p) ∧ (p x,p y) ∈ G.arcs := by
  simp only [naturalLinks,mem_filter,mem_product,ordinary]

namespace Supports

variable (h : Supports m P G p)
include h

theorem pendant (hx : x ∈ P.taxa) : (p x,Sum.inl x) ∈ G.arcs := by
  rw [← incoming,h.parent _ hx,mem_singleton]

theorem anchor (hx : x ∈ P.taxa) : p x ∈ internalNodes G :=
  mem_filter.mpr ⟨(h.shape.ends (h.pendant hx)).1,_,outgoing.mpr (h.pendant hx)⟩

theorem parent_switched (hs : switching G J) (hx : x ∈ P.taxa) :
    pre J (Sum.inl x) = {p x} := by
  exact h.shape.switch_parent hs (h.shape.kept hs (h.pendant hx)
    (by rw [h.parent _ hx,card_singleton]))

theorem sees (hs : switching G J) (hc : C ∈ clades G J P.taxa)
    (hv : C = desc J P.taxa v) (hx : x ∈ P.taxa) :
    x ∈ C ↔ reaches J v (p x) := by
  have hn : v ≠ Sum.inl x := by
    intro he
    have hl : (desc J P.taxa (Sum.inl x)).card ≤ 1 :=
      tiny (h.shape.terminal hx) hs.1 h.shape.inj
    have hh := (mem_filter.mp hc).2.1
    rw [hv,he] at hh
    omega
  rw [hv,desc,mem_filter,and_iff_right hx]
  exact reaches_parent hn (h.parent_switched hs hx)

theorem distinct : Set.InjOn p P.taxa := by
  intro x hx y hy hxy
  by_contra hne
  refine h.reduce x y ⟨hx,hy,hne,?_⟩
  intro t ht C hC
  obtain ⟨A,hs,hu⟩ := h.rows _ ht
  obtain ⟨v,_,he⟩ := mem_image.mp (mem_filter.mp (hu hC)).1
  rw [h.sees hs (hu hC) he.symm hx,h.sees hs (hu hC) he.symm hy,hxy]

omit h in
theorem active (he : (x,y) ∈ naturalLinks P G p) :
    x ∈ P.taxa ∧ y ∈ P.taxa ∧ (p x,p y) ∈ G.arcs :=
  ⟨(mem_filter.mp (natural_mem.mp he).1.1).1,(mem_filter.mp (natural_mem.mp he).1.2).1,
    (natural_mem.mp he).2⟩

theorem selected (hs : switching G J) (he : (x,y) ∈ naturalLinks P G p) :
    pre J (p y) = {p x} := by
  have ha := active he
  have hle := (mem_filter.mp (natural_mem.mp he).1.2).2
  have hpos := h.shape.pos _ (h.shape.ends ha.2.2).2 (h.shape.no_root ha.2.2)
  exact h.shape.switch_parent hs (h.shape.kept hs ha.2.2 (le_antisymm hle hpos))

theorem extends_order (he : (x,y) ∈ naturalLinks P G p) : up P x y := by
  obtain ⟨hx,hy,_⟩ := active he
  intro t ht C hc hxc
  obtain ⟨J,hs,hu⟩ := h.rows _ ht
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp (hu hc)).1
  have hr := (h.sees hs (hu hc) hv.symm hx).mp hxc
  exact (h.sees hs (hu hc) hv.symm hy).mpr (Relation.ReflTransGen.tail hr
    (incoming.mp ((h.selected hs he).symm ▸ mem_singleton_self _)))

theorem separation (hs : switching G J) (he : (x,y) ∈ naturalLinks P G p)
    (hc : C ∈ clades G J P.taxa) (hb : breaks C (x,y))
    (hv : C = desc J P.taxa v) : v = p y := by
  obtain ⟨hx,hy,_⟩ := active he
  have hr := (h.sees hs hc hv hy).mp hb.2
  by_contra hn
  exact hb.1 ((h.sees hs hc hv hx).mpr ((reaches_parent hn (h.selected hs he)).mp hr))

theorem pair_exit (he : (x,y) ∈ naturalLinks P G p) :
    post G.arcs (p x) = {Sum.inl x,p y} := by
  obtain ⟨hx,hy,hedge⟩ := active he
  have ht := h.pendant hx
  have hn : Sum.inl x ≠ p y := by
    intro hh
    exact h.shape.extinct hx (hh.symm ▸ h.pendant hy)
  have hh := h.shape.low (p x) (h.shape.ends ht).1
    (mem_filter.mp (natural_mem.mp he).1.1).2 ⟨_,outgoing.mpr ht⟩
  refine (eq_of_subset_of_card_le (insert_subset (outgoing.mpr ht)
    (singleton_subset_iff.mpr (outgoing.mpr hedge))) ?_).symm
  rw [hh,card_eq_two.mpr ⟨_,_,hn,rfl⟩]

theorem tracks : Tracks P (naturalLinks P G p) := by
  constructor
  · rintro ⟨x,y⟩ he
    exact ⟨(active he).1,(active he).2.1⟩
  · rintro ⟨x,y⟩ he
    exact ⟨fun hh => h.shape.no_loop ((show x = y from hh) ▸ (active he).2.2),
      h.extends_order he⟩
  · rintro ⟨x,y⟩ hx ⟨a,b⟩ ha hxa
    change x = a at hxa
    subst a
    obtain ⟨hx',hy,he⟩ := active hx
    have ho := outgoing.mpr he
    rw [h.pair_exit ha] at ho
    have hn : p y ≠ Sum.inl x := fun heq => h.shape.extinct hx' (heq ▸ h.pendant hy)
    have heq := mem_singleton.mp ((mem_insert.mp ho).resolve_left hn)
    exact Prod.ext rfl (h.distinct hy (active ha).2.1 heq)
  rintro ⟨x,y⟩ hx ⟨a,b⟩ ha hyb
  change y = b at hyb
  subst b
  have hle := (mem_filter.mp (natural_mem.mp hx).1.2).2
  have he := card_le_one_iff.mp hle (incoming.mpr (active hx).2.2)
    (incoming.mpr (active ha).2.2)
  exact Prod.ext (h.distinct (active hx).1 (active ha).1 he) rfl

theorem sparse : SparseCuts P (naturalLinks P G p) := by
  rintro t ht C hc ⟨x,y⟩ he ⟨a,b⟩ hf he' hf'
  obtain ⟨J,hs,hu⟩ := h.rows _ ht
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp (hu hc)).1
  have h1 := h.separation hs he (hu hc) he' hv.symm
  have h2 := h.separation hs hf (hu hc) hf' hv.symm
  exact h.tracks.inc he hf (h.distinct (active he).2.1 (active hf).2.1 (h1.symm.trans h2))


theorem chase (hs : switching G J) (hp : path (naturalLinks P G p) a b)
    (hz : z ∈ P.taxa) (hr : reaches J (p a) (Sum.inl z)) :
    (path (naturalLinks P G p) a z ∧ path (naturalLinks P G p) z b) ∨
    reaches J (p b) (Sum.inl z) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr hr
  | @head i j he hp ih =>
    have hi := (active he).1
    rcases Relation.ReflTransGen.cases_head hr with hh | ⟨w,hw,hw'⟩
    · exact (h.shape.extinct hz (hh ▸ h.pendant hi)).elim
    have hs' := outgoing.mpr (hs.1 hw)
    rw [h.pair_exit he] at hs'
    rcases mem_insert.mp hs' with heq | heq
    · rw [heq] at hw'
      have hzi := Sum.inl.inj (silent (h.shape.terminal hi) hs.1 hw')
      exact Or.inl (hzi ▸ And.intro (path.refl i) ((path.step he).trans hp))
    rw [mem_singleton.mp heq] at hw'
    rcases ih hw' with ⟨hy,hy'⟩ | hy
    · exact Or.inl ⟨(path.step he).trans hy,hy'⟩
    exact Or.inr hy

theorem clean : Clean P (naturalLinks P G p) := by
  rintro a b ⟨hp,t,ht,C,hc,D,hd,ha,hb,hbd,z,hzc,hzd,hn⟩
  obtain ⟨J,hs,hu⟩ := h.rows _ ht
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp (hu hc)).1
  obtain ⟨w,_,hw⟩ := mem_image.mp (mem_filter.mp (hu hd)).1
  obtain ⟨⟨x,y⟩,he,hbr,hax,hyb⟩ := path.cross hp ha hb
  have heq := h.separation hs he (hu hc) hbr hv.symm
  change v = p y at heq
  rw [← hv,heq] at hzc
  obtain ⟨hz,hz'⟩ := mem_filter.mp hzc
  rcases h.chase hs hyb hz hz' with ⟨hyz,hzb⟩ | hz''
  · exact hn ⟨hax.trans ((path.step he).trans hyz),hzb⟩
  have hb' := h.tracks.finish hyb (active he).2.1
  have hr := (h.sees hs (hu hd) hw.symm hb').mp hbd
  rw [← hw] at hzd
  exact hzd (mem_filter.mpr ⟨hz,Relation.ReflTransGen.trans hr hz''⟩)

end Supports

end TemporalRefinement
