module

public import PairwiseBlob.TrekDefs
public import PairwiseBlob.Entry

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

theorem Leg.walk (p : Leg G u v P E) : Walk G u v P := by
  induction p with
  | base => exact .base _
  | step _ e ih => exact ih.step e

theorem Walk.enrich (p : Walk G u v P) : ∃ E, Leg G u v P E := by
  induction p with
  | base => exact ⟨_, .base _⟩
  | step _ e ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, h.step e⟩

theorem Leg.arc (p : Leg G u v P E) {e : V × V} (h : e ∈ E) :
    G.edge e.1 e.2 ∧ e.1 ∈ P ∧ e.2 ∈ P ∧ G.rank u < G.rank e.2 := by
  induction p with
  | base => simp at h
  | step p d ih =>
    rcases mem_insert.mp h with rfl | h
    · exact ⟨d, mem_insert_of_mem p.walk.dst, mem_insert_self _ _,
        p.walk.le.trans_lt (G.rises d)⟩
    obtain ⟨e, hx, hy, hu⟩ := ih h
    exact ⟨e, mem_insert_of_mem hx, mem_insert_of_mem hy, hu⟩

theorem Leg.last (p : Leg G u v P E) (hne : u ≠ v) :
    ∃ x, (x,v) ∈ E ∧ G.edge x v := by
  cases p with
  | base => exact (hne rfl).elim
  | step _ e => exact ⟨_, mem_insert_self _ _, e⟩

theorem Leg.append (p : Leg G u v P E) (q : Leg G v w Q F) :
    Leg G u w (P ∪ Q) (E ∪ F) := by
  induction q with
  | base => simpa [p.walk.dst] using p
  | step _ e ih => simpa using ih.step e

theorem Leg.straight (p : Leg G u v P E) (q : Leg G v w Q F) :
    Disjoint E F := by
  refine disjoint_left.mpr fun e hp hq => ?_
  exact (Nat.not_le_of_lt (q.arc hq).2.2.2) (p.walk.ranks (p.arc hp).2.2.1).2.1

theorem Leg.fork (p : Leg G u v P E) (q : Leg G u w Q F)
    (hs : ∀ z ∈ P, z ∈ Q → z = u) : Disjoint E F := by
  refine disjoint_left.mpr fun e hp hq => ?_
  have he := hs _ (p.arc hp).2.2.1 (q.arc hq).2.2.1
  exact Nat.ne_of_lt (p.arc hp).2.2.2 (congrArg G.rank he.symm)

theorem Leg.split (p : Leg G u v P E) (hx : x ∈ P) :
    ∃ L R F H, Leg G u x L F ∧ Leg G x v R H ∧ L ∪ R = P ∧ F ∪ H = E := by
  induction p with
  | base =>
    obtain rfl := mem_singleton.mp hx
    exact ⟨_, _, _, _, .base _, .base _, by simp, by simp⟩
  | step q e ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨_, _, _, _, q.step e, .base _, by simp, by simp⟩
    obtain ⟨_, _, _, _, pl, pr, hp, he⟩ := ih hx
    exact ⟨_, _, _, _, pl, pr.step e, by simp [hp], by simp [he]⟩

theorem Leg.colour (p : Leg G u v P E) {C : V → Prop}
    (h : ∀ e ∈ E, C e.1 ↔ C e.2) : C u ↔ C v := by
  induction p with
  | base => rfl
  | step _ _ ih =>
    exact (ih (fun _ he => h _ (mem_insert_of_mem he))).trans (h _ (mem_insert_self _ _))

theorem total_union (l : Lengths V) (hd : Disjoint E F) :
    total l (E ∪ F) = total l E + total l F := sum_union hd

theorem Trek.symm (p : Trek G u v E) : Trek G v u E := by
  obtain ⟨t, P, Q, F, H, p, q, hs, rfl⟩ := p
  exact ⟨_, _, _, _, _, q, p, fun z hx hy => hs z hy hx, union_comm _ _⟩

theorem Trek.arc (p : Trek G u v E) {e : V × V} (h : e ∈ E) :
    G.edge e.1 e.2 ∧ (Reaches G e.2 u ∨ Reaches G e.2 v) := by
  obtain ⟨t, P, Q, F, H, p, q, _, rfl⟩ := p
  rcases mem_union.mp h with h | h
  · exact ⟨(p.arc h).1, .inl (p.walk.suffix_path (p.arc h).2.2.1)⟩
  exact ⟨(q.arc h).1, .inr (q.walk.suffix_path (q.arc h).2.2.1)⟩

theorem Trek.colour (p : Trek G u v E) {C : V → Prop}
    (h : ∀ e ∈ E, C e.1 ↔ C e.2) : C u ↔ C v := by
  obtain ⟨t, P, Q, F, H, p, q, _, rfl⟩ := p
  exact (p.colour (fun _ he => h _ (mem_union_left _ he))).symm.trans
    (q.colour fun _ he => h _ (mem_union_right _ he))

theorem Trek.pendant (p : Trek N.toDAG (N.taxon a) (N.taxon b) E) (hne : a ≠ b)
    (h : N.edge u (N.taxon a)) : (u,N.taxon a) ∈ E := by
  obtain ⟨t, P, Q, F, H, p, q, _, rfl⟩ := p
  have hn : t ≠ N.taxon a := by
    rintro rfl
    obtain ⟨_, e, _⟩ := q.walk.first (N.injective.ne hne)
    exact N.terminal a _ e
  obtain ⟨x, hx, e⟩ := p.last hn
  obtain ⟨_, _, hi⟩ := N.pendant a
  have hu := (hi _ h).trans (hi _ e).symm
  exact mem_union_left _ (hu.symm ▸ hx)

theorem Joined.walk (jp : Joined N P u) (hx : x ∈ P) :
    ∃ R, Walk N.toDAG u x R ∧ R ⊆ P := by
  induction n : N.rank x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : x = u
    · subst x
      exact ⟨_, .base _, singleton_subset_iff.mpr hx⟩
    obtain ⟨y, hy, e⟩ := jp x hx h
    obtain ⟨_, p, hsub⟩ := ih _ (by have := N.rises e; omega) hy rfl
    exact ⟨_, p.step e, insert_subset hx hsub⟩

theorem meet_last (p : Walk G u x P) (q : Walk G u y Q) :
    ∃ t L R, Walk G t x L ∧ Walk G t y R ∧
      (∀ z ∈ L, z ∈ R → z = t) ∧ L ⊆ P ∧ R ⊆ Q := by
  obtain ⟨t, ht, hm⟩ := exists_max_image (P ∩ Q) G.rank ⟨u, mem_inter.mpr ⟨p.src, q.src⟩⟩
  obtain ⟨_, L, _, l, _, hl⟩ := p.split (mem_inter.mp ht).1
  obtain ⟨_, R, _, r, _, hr⟩ := q.split (mem_inter.mp ht).2
  refine ⟨_, _, _, l, r, fun z hz hz' => ?_, hl, hr⟩
  exact ((l.ranks hz).2.2.1 (le_antisymm (l.ranks hz).1
    (hm z (mem_inter.mpr ⟨hl hz, hr hz'⟩)))).symm

theorem Joined.trek (jp : Joined N P u) (hx : x ∈ P) (hy : y ∈ P) :
    ∃ E, Trek N.toDAG x y E ∧ ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P := by
  obtain ⟨_, p, hp⟩ := jp.walk hx
  obtain ⟨_, q, hq⟩ := jp.walk hy
  obtain ⟨_, _, _, l, r, hs, hl, hr⟩ := meet_last p q
  obtain ⟨F, f⟩ := l.enrich
  obtain ⟨H, h⟩ := r.enrich
  refine ⟨F ∪ H, ⟨_, _, _, _, _, f, h, hs, rfl⟩, fun _ he => ?_⟩
  rcases mem_union.mp he with he | he
  · exact ⟨hp (hl (f.arc he).2.1), hp (hl (f.arc he).2.2.1)⟩
  exact ⟨hq (hr (h.arc he).2.1), hq (hr (h.arc he).2.2.1)⟩

end PairwiseBlob.Network
