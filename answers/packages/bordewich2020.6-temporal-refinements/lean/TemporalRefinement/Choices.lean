module

public import TemporalRefinement.Splice

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}

variable {F : Finset V} {i a : ℕ}


def Together (G H : Graph) (p : ℕ → V) (r : V) (y : ℕ) (A B : Finset Arc) : Prop :=
  switching G A ∧ switching H B ∧ pre A r = {p y} ∧
    ∀ v ∈ H.vertices, pre A v = pre B v

theorem reaches_parent (hne : v ≠ w) (hs : pre A w = {s}) :
    reaches A v w ↔ reaches A v s := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with hh | ⟨u,hu,huw⟩
    · exact (hne hh.symm).elim
    have hij : u ∈ pre A w := incoming.mpr huw
    rw [hs,mem_singleton] at hij
    exact hij ▸ hu
  intro h
  exact Relation.ReflTransGen.tail h (incoming.mp (hs.symm ▸ mem_singleton_self _))

namespace Fringe

variable (h : Fringe m G H X q p x D r)

include h


theorem select (ha : switching G A) :
    ∃ y ∈ D, ∃ B, Together G H p r y A B := by
  obtain ⟨d,hd⟩ := h.donors
  have he : (p d,r) ∈ G.arcs := incoming.mp (h.branch.symm ▸ mem_image_of_mem _ hd)
  have hr := ha.2 _ h.node (h.top.no_root he)
  obtain ⟨w,hw⟩ := card_eq_one.mp hr
  have hw' : w ∈ pre G.arcs r := incoming.mpr (ha.1 (incoming.mp
    (show w ∈ pre A r from hw.symm ▸ mem_singleton_self _)))
  rw [h.branch] at hw'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw'
  let B := A.filter fun e => e.2 ∈ H.vertices
  have same (v : V) (hv : v ∈ H.vertices) : pre A v = pre B v := by
    ext w
    rw [incoming,incoming]
    exact ⟨fun he => mem_filter.mpr ⟨he,hv⟩,fun he => (mem_filter.mp he).1⟩
  refine ⟨y,hy,B,ha,⟨?_,?_⟩,hw,same⟩
  · rintro ⟨a,b⟩ he
    obtain ⟨he',hb⟩ := mem_filter.mp he
    exact h.old_edge (ha.1 he') hb
  intro v hv hn
  rw [← same v hv]
  exact ha.2 _ (h.old_sub hv) (by rw [h.root];exact hn)

theorem extend (hb : switching H B) (hy : y ∈ D) :
    ∃ A, Together G H p r y A B := by
  let preds (v : V) := if v ∈ H.vertices then pre B v else
    if v = r then ({p y} : Finset V) else pre G.arcs v
  let A := arcsFrom G.vertices preds
  have hpre (v : V) (hv : v ∈ H.vertices) : pre A v = pre B v := by
    exact (arcsFrom_pre (h.old_sub hv)).trans (ite_eq_left hv)
  have hr : pre A r = {p y} := by
    have he := disjoint_right.mp h.clear (mem_insert_self _ _)
    rw [show pre A r = preds r from arcsFrom_pre h.node]
    simp only [preds,ite_eq_right he,ite_true]
  have rem (v : V) (hv : v ∈ rim q D x r) (hne : v ≠ r) : pre A v = pre G.arcs v := by
    rw [show pre A v = preds v from arcsFrom_pre (h.new_sub hv)]
    simp only [preds,ite_eq_right (disjoint_right.mp h.clear hv),ite_eq_right hne]
  refine ⟨A,⟨?_,?_⟩,hb,hr,hpre⟩
  · rintro ⟨a,b⟩ he
    have hb' := (arcsFrom_mem.mp he).1
    have hh := incoming.mpr he
    rw [h.cut] at hb'
    rcases mem_union.mp hb' with ho | ho
    · rw [hpre b ho] at hh
      exact h.lift_edge (hb.1 (incoming.mp hh))
    by_cases hn : b = r
    · rw [hn,hr,mem_singleton] at hh
      have hx : (p y,r) ∈ G.arcs := by rw [← incoming,h.branch];exact mem_image_of_mem _ hy
      rw [hh,hn]
      exact hx
    rw [rem _ ho hn] at hh
    exact incoming.mp hh
  intro v hv hn
  rw [h.cut] at hv
  rcases mem_union.mp hv with hv | hv
  · rw [hpre v hv]
    exact hb.2 _ hv (by rwa [← h.root])
  by_cases he : v = r
  · rw [he,hr,card_singleton]
  rw [rem _ hv he]
  rcases mem_insert.mp ((mem_insert.mp hv).resolve_left he) with heq | heq
  · rw [heq,h.low_x]
  obtain ⟨d,hd,rfl⟩ := mem_image.mp heq
  rw [h.shoots d hd,card_singleton]

theorem reaches_old (c : Together G H p r y A B) (hw : w ∈ H.vertices) :
    reaches A v w ↔ reaches B v w := by
  constructor
  · intro hu
    induction hu with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ he ih =>
      have hp : a ∈ pre A b := incoming.mpr he
      rw [c.2.2.2 b hw] at hp
      have hmb := incoming.mp hp
      have hma := (h.stem.ends (c.2.1.1 hmb)).1
      exact Relation.ReflTransGen.tail (ih hma) hmb
  intro hu
  have sub : B ⊆ A := by
    rintro ⟨a,b⟩ he
    have hb := (h.stem.ends (c.2.1.1 he)).2
    exact incoming.mp ((c.2.2.2 b hb).symm ▸ incoming.mpr he)
  clear hw
  induction hu with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact Relation.ReflTransGen.tail ih (sub he)

theorem reaches_survivor (c : Together G H p r y A B) (hv : v ∈ H.vertices)
    (hi : i ∈ X.erase x) : reaches A v (q i) ↔ reaches B v (p i) := by
  rw [← h.reaches_old c (h.slot i hi)]
  by_cases hd : i ∈ D
  · have he : (p i,q i) ∈ G.arcs := incoming.mp
      ((h.shoots i hd).symm ▸ mem_singleton_self _)
    have hp := h.top.kept c.1 he (by rw [h.shoots i hd,card_singleton])
    exact reaches_parent ((h.ne_old hv).2.2 i hd) (h.top.switch_parent c.1 hp)
  rw [h.rest _ hi hd]

theorem reaches_new (c : Together G H p r y A B) (hv : v ∈ H.vertices)
    (hy : y ∈ D) : reaches A v (q x) ↔ reaches B v (p y) := by
  rw [← h.reaches_old c (h.port hy),← reaches_parent (h.ne_old hv).1 c.2.2.1]
  by_cases hn : r = q x
  · rw [hn]
  have he : (r,q x) ∈ G.arcs := incoming.mp ((h.last hn).symm ▸ mem_singleton_self _)
  have hp := h.top.kept c.1 he h.low_x
  exact reaches_parent ((h.ne_old hv).2.1) (h.top.switch_parent c.1 hp)

end Fringe

end TemporalRefinement
