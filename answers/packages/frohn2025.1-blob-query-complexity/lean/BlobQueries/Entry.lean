module

public import BlobQueries.Disjoint

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V} {σ : Switch N}

variable {A B Y : Finset α}

def Required (N : Model α V) (A : Finset α) (v : V) :=
  ∀ a ∈ A, ∀ ⦃P⦄, Walk N.toDAG N.root (N.taxon a) P → v ∈ P

structure Entry (N : Model α V) (A B : Finset α) (v : V) : Prop where
  via : Required N A v
  away : ¬N.Active B v
  one : ∃ u, N.edge u v ∧ ∀ p, N.edge p v → p = u

theorem Required.reaches (h : Required N A v) {a : α} (ha : a ∈ A) :
    Reaches N.toDAG v (N.taxon a) := by
  obtain ⟨P, p⟩ := N.root_reaches (N.taxon a)
  exact p.suffix_path (h a ha p)

theorem Required.internal (h : Required N A v) (hm : 2 ≤ A.card) (a : α) :
    v ≠ N.taxon a := by
  intro he
  obtain ⟨b, hb, hn⟩ := exists_mem_ne hm a
  obtain ⟨w, e, _⟩ := (h.reaches hb).first (by rw [he]; exact N.injective.ne hn.symm)
  rw [he] at e
  exact N.terminal a w e

theorem Controls.required (h : Controls N A B v) (hb : B.Nonempty) :
    Required N A v := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨_, q⟩ := N.root_reaches (N.taxon b)
  exact fun a ha _ p => h a ha b hb p q

theorem Controls.no_blue (h : Controls N A B v) (e : N.edge v u) (ha : N.Active A u) :
    ¬N.Active B u := by
  obtain ⟨a, ha, _, p⟩ := ha
  rintro ⟨b, hb, _, q⟩
  have hv := h a ha b hb p q
  exact (Nat.not_le_of_lt (N.rises e)) (p.ranks hv).1

theorem Required.child (h : Required N A v) (hm : 2 ≤ A.card)
    (huniq : ∀ y, N.edge v y → N.Active A y → y = x) : Required N A x := by
  intro a ha P p
  obtain ⟨_, _, _, r, _, sub⟩ := p.split (h a ha p)
  have he : ∃ y, N.edge v y ∧ N.Active A y ∧ y ∈ P := by
    have step {w R} (q : Walk N.toDAG v w R) (hn : v ≠ w) :
        ∃ y ∈ R, N.edge v y := by
      induction q with
      | base => exact (hn rfl).elim
      | @step z w _ q e ih =>
        by_cases hz : v = z
        · subst z; exact ⟨w, mem_insert_self _ _, e⟩
        obtain ⟨y, hy, he⟩ := ih hz
        exact ⟨y, mem_insert_of_mem hy, he⟩
    obtain ⟨y, hy, e⟩ := step r (h.internal hm a)
    exact ⟨y, e, ⟨a, ha, r.suffix_path hy⟩, sub hy⟩
  obtain ⟨y, e, hy, hp⟩ := he
  exact (huniq _ e hy) ▸ hp

theorem Required.only_parent (h : Required N A v)
    (huniq : ∀ y, N.edge v y → N.Active A y → y = x)
    (hx : N.Active A x) (e : N.edge v x)
    (p : V) (hp : N.edge p x) : p = v := by
  obtain ⟨a, ha, _, q⟩ := hx
  obtain ⟨_, r⟩ := N.root_reaches p
  have e' := N.rises e
  have hv := h a ha ((r.step hp).append q)
  have hr : Reaches N.toDAG v p := by
    rcases mem_union.mp hv with hv | hv
    · rcases mem_insert.mp hv with he | hm
      · exact (Nat.ne_of_lt e' (congrArg N.rank he)).elim
      exact r.suffix_path hm
    exact ((Nat.not_le_of_lt e') (q.ranks hv).1).elim
  by_contra hn
  obtain ⟨y, ey, ry⟩ := hr.first (Ne.symm hn)
  have hy := huniq y ey ⟨a, ha, ry.trans ((Reaches.single hp).trans ⟨_, q⟩)⟩
  subst y
  exact (Nat.not_le_of_lt (N.rises hp)) ry.le

theorem Controls.entry (h : Controls N A B v) (hm : 2 ≤ A.card) (hb : B.Nonempty) :
    ∃ u, Entry N A B u := by
  have hr := h.required hb
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨x, ex, hx⟩ := (hr.reaches ha).first (hr.internal hm a)
  have hax : N.Active A x := ⟨a, ha, hx⟩
  by_cases huniq : ∀ y, N.edge v y → N.Active A y → y = x
  · exact ⟨x, hr.child hm huniq, h.no_blue ex hax,
      v, ex, hr.only_parent huniq hax ex⟩
  push Not at huniq
  obtain ⟨y, ey, hay, hy⟩ := huniq
  have hnb : ¬N.Active B v := by
    rintro ⟨b, hbb, p⟩
    obtain ⟨z, ez, hz⟩ := p.first (hr.internal hm b)
    rcases N.binary ey ex hy ez with rfl | rfl
    · exact h.no_blue ey hay ⟨b, hbb, hz⟩
    exact h.no_blue ex hax ⟨b, hbb, hz⟩
  have hv : v ≠ N.root := by
    intro eq
    obtain ⟨b, hb⟩ := hb
    exact hnb ⟨b, hb, eq.symm ▸ N.root_reaches (N.taxon b)⟩
  obtain ⟨p, ep⟩ := N.incoming v hv
  exact ⟨v, hr, hnb, p, ep, fun _ e => N.tree_node ey ex hy e ep⟩

variable [DecidableEq α]

theorem Entry.active (h : Entry N A (Y \ A) v) (hx : N.Active Y x)
    (p : Reaches N.toDAG v x) : N.Active A x := by
  obtain ⟨a, ha, q⟩ := hx
  have hm : a ∈ A := by
    by_contra hn
    exact h.away ⟨a, mem_sdiff.mpr ⟨ha, hn⟩, p.trans q⟩
  exact ⟨a, hm, q⟩

theorem Entry.boundary (h : Entry N A (Y \ A) v) (ha : A.Nonempty) (hs : A ⊆ Y) :
    N.Boundary Y (Reaches N.toDAG v) := by
  obtain ⟨u, eu, huniq⟩ := h.one
  obtain ⟨a, ha⟩ := ha
  have hun : ¬Reaches N.toDAG v u := fun p => (Nat.not_le_of_lt (N.rises eu)) p.le
  refine ⟨u, v, eu, ⟨a, hs ha, h.via.reaches ha⟩,
    fun e => hun (e.mpr (.refl _ _)), ?_⟩
  intro x y e hy hcross
  have hx : ¬Reaches N.toDAG v x := fun p =>
    hcross (iff_of_true p (p.trans (.single e)))
  have p : Reaches N.toDAG v y := by
    by_contra hn
    exact hcross (iff_of_false hx hn)
  have he : y = v := by
    by_contra hn
    have hr := p.lt (Ne.symm hn)
    obtain ⟨b, hb, _, q⟩ := h.active hy p
    obtain ⟨_, r⟩ := N.root_reaches x
    have hv := h.via b hb ((r.step e).append q)
    rcases mem_union.mp hv with hv | hv
    · exact hx (r.suffix_path ((mem_insert.mp hv).resolve_left (Ne.symm hn)))
    exact (Nat.not_le_of_lt hr) (q.ranks hv).1
  exact ⟨huniq _ (he ▸ e), he⟩

theorem Entry.split (h : Entry N A (Y \ A) v) (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty) : N.Split Y A := by
  refine ⟨hs, ha, hb, _, h.boundary ha hs, ?_⟩
  intro a hy
  refine ⟨fun p => ?_, fun hm => h.via.reaches hm⟩
  by_contra hn
  exact h.away ⟨a, mem_sdiff.mpr ⟨hy, hn⟩, p⟩

theorem Model.Split.opposite (h : N.Split Y A) : N.Split Y (Y \ A) := by
  obtain ⟨U, hu, he⟩ := h.cut
  exact ⟨sdiff_subset, h.neg, by rw [Finset.sdiff_sdiff_eq_self h.sub]; exact h.pos,
    _, hu.opposite, fun a ha => by simp [he a ha, ha]⟩

theorem Model.pendant_split (N : Model α V) (hs : A ⊆ Y) (ha : A.card = 1)
    (hb : (Y \ A).Nonempty) : N.Split Y A := by
  obtain ⟨a, rfl⟩ := card_eq_one.mp ha
  have h : Entry N {a} (Y \ {a}) (N.taxon a) := by
    refine ⟨?_, ?_, N.pendant a⟩
    · intro b h _ p
      rw [mem_singleton.mp h] at p
      exact p.dst
    rintro ⟨b, hb, p⟩
    have hn : b ≠ a := fun e => (mem_sdiff.mp hb).2 (mem_singleton.mpr e)
    obtain ⟨x, ex, _⟩ := p.first (N.injective.ne hn.symm)
    exact N.terminal a _ ex
  exact h.split hs (singleton_nonempty a) hb

/-- `lem:entry` One side has a single entering arc on the ancestor graph. -/
theorem controls_split (h : Controls N A (Y \ A) v) (hs : A ⊆ Y) (ha : A.Nonempty)
    (hb : (Y \ A).Nonempty) : N.Split Y A := by
  by_cases hm : 2 ≤ A.card
  · obtain ⟨_, he⟩ := h.entry hm hb
    exact he.split hs ha hb
  exact N.pendant_split hs (by have := card_pos.mpr ha; omega) hb

/-- `thm:bridge` The bridge splits are exactly the common splits of the displayed trees. -/
theorem split_iff_common [Fintype V] (N : Model α V) (Y A : Finset α) :
    N.Split Y A ↔ N.Common Y A := by
  refine ⟨Model.Split.common, fun h => ?_⟩
  have hctrl := common_controls h
  obtain ⟨hs, ha, hb, _⟩ := h
  rcases hctrl with ⟨_, hv⟩ | ⟨v, hv⟩
  · exact controls_split hv hs ha hb
  have he := Finset.sdiff_sdiff_eq_self hs
  have hc : Controls N (Y \ A) (Y \ (Y \ A)) v := by rw [he]; exact hv
  have h' := controls_split hc sdiff_subset hb (he.symm ▸ ha)
  rw [← he]
  exact h'.opposite

end BlobQueries.Network
