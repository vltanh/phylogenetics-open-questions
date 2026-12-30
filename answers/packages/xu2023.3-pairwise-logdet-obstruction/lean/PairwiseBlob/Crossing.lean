module

public import PairwiseBlob.Leg

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

/-- The descendant side is coloured true. The head of the bridge is v. -/
structure Cut (N : Model α V) (Y A B : Finset α) (C : V → Prop) (u v : V) : Prop where
  edge : N.edge u v
  active : N.Active Y v
  outside : ¬C u
  inside : C v
  root : ¬C N.root
  only : ∀ x y, N.edge x y → N.Active Y y → ¬(C x ↔ C y) → x = u ∧ y = v
  yes : ∀ a ∈ A, a ∈ Y ∧ C (N.taxon a)
  no : ∀ b ∈ B, b ∈ Y ∧ ¬C (N.taxon b)

variable {C : V → Prop}

theorem orient (hc : N.Boundary Y C) (hr : ¬C N.root)
    (ha : ∀ a ∈ A, a ∈ Y ∧ C (N.taxon a))
    (hb : ∀ b ∈ B, b ∈ Y ∧ ¬C (N.taxon b)) :
    ∃ u v, Cut N Y A B C u v := by
  obtain ⟨u, v, e, hv, hne, hu⟩ := hc
  have he := fun x y hxy hy hdiff => (hu x y hxy hy hdiff).2
  have hnu : ¬C u := by
    obtain ⟨P, p⟩ := N.root_reaches u
    have hn (z) (hz : z ∈ P) (_ : z ≠ N.root) : z ≠ v :=
      ne_of_apply_ne N.rank (Nat.ne_of_lt ((p.ranks hz).2.1.trans_lt (N.rises e)))
    exact (colour_route he p (hv.mono (.single e)) hn).not.mp hr
  exact ⟨u, v, e, hv, hnu, by_contra fun h => hne (iff_of_false hnu h), hr, hu, ha, hb⟩

theorem Model.Split.oriented [DecidableEq α] (h : N.Split Y A) :
    (∃ C u v, Cut N Y A (Y \ A) C u v) ∨ ∃ C u v, Cut N Y (Y \ A) A C u v := by
  obtain ⟨C, hc, hm⟩ := h.cut
  have ha := fun a ha => And.intro (h.sub ha) ((hm a (h.sub ha)).mpr ha)
  have hb (b) (hb : b ∈ Y \ A) : b ∈ Y ∧ ¬C (N.taxon b) :=
    ⟨(mem_sdiff.mp hb).1, (hm _ (mem_sdiff.mp hb).1).not.mpr (mem_sdiff.mp hb).2⟩
  by_cases hr : C N.root
  · exact .inr ⟨_, orient hc.opposite (not_not.mpr hr) hb
      (fun a h' => ⟨(ha a h').1, not_not.mpr (ha a h').2⟩)⟩
  exact .inl ⟨_, orient hc hr ha hb⟩

theorem Cut.through (h : Cut N Y A B C u v) (p : Walk N.toDAG x y P)
    (hy : N.Active Y y) (hx : ¬C x) (hc : C y) : v ∈ P ∧ u ∈ P := by
  induction p with
  | base => exact (hx hc).elim
  | @step a b _ p e ih =>
    by_cases ha : C a
    · obtain ⟨hv, hu⟩ := ih (hy.mono (.single e)) ha
      exact ⟨mem_insert_of_mem hv, mem_insert_of_mem hu⟩
    obtain ⟨rfl, rfl⟩ := h.only _ _ e hy (fun hi => ha (hi.mpr hc))
    exact ⟨mem_insert_self _ _, mem_insert_of_mem p.dst⟩

theorem Cut.forward (h : Cut N Y A B C u v) (hx : C x)
    (p : Walk N.toDAG x y P) (hy : N.Active Y y) : C y := by
  obtain ⟨_, q⟩ := N.root_reaches x
  have hv := (h.through q (hy.mono ⟨_, p⟩) h.root hx).1
  exact (colour_route (fun a b e ha hd => (h.only a b e ha hd).2) p hy
    (fun z hz hn => ne_of_apply_ne N.rank (Nat.ne_of_lt
      ((q.ranks hv).2.1.trans_lt (p.after hz hn.symm))).symm)).mp hx

theorem Cut.mixed (h : Cut N Y A B C u v) (ha : a ∈ A) (hb : b ∈ B)
    (p : Walk N.toDAG x (N.taxon a) P) (q : Walk N.toDAG x (N.taxon b) Q) :
    v ∈ P ∧ u ∈ P := by
  have hn : ¬C x := fun hx =>
    (h.no _ hb).2 (h.forward hx q ⟨_, (h.no _ hb).1, .refl _ _⟩)
  exact h.through p ⟨_, (h.yes _ ha).1, .refl _ _⟩ hn (h.yes _ ha).2

theorem Cut.controls (h : Cut N Y A B C u v) : Controls N A B v :=
  fun _ ha _ hb _ _ _ p q => (h.mixed ha hb p q).1

theorem Controls.splice (h : Controls N A B v) (ha : a ∈ A) (hd : d ∈ B)
    (p : Leg N.toDAG x v P E) (q : Leg N.toDAG x (N.taxon d) Q F)
    (hs : ∀ z ∈ P, z ∈ Q → z = x) (r : Leg N.toDAG v (N.taxon a) R U) :
    ∃ H, Trek N.toDAG (N.taxon a) (N.taxon d) H ∧
      total l H = (total l E + total l U) + total l F := by
  have hp : ∀ z ∈ P ∪ R, z ∈ Q → z = x := by
    intro z hz hq
    rcases mem_union.mp hz with hz | hz
    · exact hs _ hz hq
    by_cases he : v = z
    · exact hs _ (he ▸ p.walk.dst) hq
    obtain ⟨_, _, _, r', _, _⟩ := r.walk.split hz
    obtain ⟨_, _, _, q', _, _⟩ := q.walk.split hq
    exact ((Nat.not_le_of_lt (r.walk.after hz he)) (r'.ranks (h _ ha _ hd r' q')).1).elim
  refine ⟨_, ⟨_, _, _, _, _, p.append r, q, hp, rfl⟩, ?_⟩
  rw [total_union _ ((p.append r).fork q hp), total_union _ (p.straight r)]

theorem Controls.exchange (h : Controls N A B v) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ B) (hd : d ∈ B) (l : Lengths V)
    (e : Trek N.toDAG (N.taxon a) (N.taxon c) E)
    (f : Trek N.toDAG (N.taxon b) (N.taxon d) F) :
    ∃ U W, Trek N.toDAG (N.taxon a) (N.taxon d) U ∧
      Trek N.toDAG (N.taxon b) (N.taxon c) W ∧
      total l E + total l F = total l U + total l W := by
  obtain ⟨_, _, _, _, _, p, q, hs, rfl⟩ := e
  obtain ⟨_, _, _, _, _, p', q', hs', rfl⟩ := f
  obtain ⟨_, _, _, _, p₁, p₂, hp, he⟩ := p.split (h _ ha _ hc p.walk q.walk)
  obtain ⟨_, _, _, _, p₃, p₄, hp', he'⟩ := p'.split (h _ hb _ hd p'.walk q'.walk)
  obtain ⟨_, u, hu⟩ := h.splice (l := l) ha hd p₃ q'
    (fun z hz => hs' z (hp' ▸ mem_union_left _ hz)) p₂
  obtain ⟨_, w, hw⟩ := h.splice (l := l) hb hc p₁ q
    (fun z hz => hs z (hp ▸ mem_union_left _ hz)) p₄
  refine ⟨_, _, u, w, ?_⟩
  rw [hu, hw, total_union _ (p.fork q hs), total_union _ (p'.fork q' hs'), ← he, ← he',
    total_union _ (p₁.straight p₂), total_union _ (p₃.straight p₄)]
  ac_rfl

theorem Controls.balanced (h : Controls N A B v) (l : Lengths V) :
    Balanced (N.data l) A B := by
  have sub (a b c d) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B) (hd : d ∈ B) :
      sumset (N.data l a c) (N.data l b d) ⊆ sumset (N.data l a d) (N.data l b c) := by
    rintro _ ⟨_, ⟨E, e, rfl⟩, _, ⟨F, f, rfl⟩, rfl⟩
    obtain ⟨_, _, u, w, he⟩ := h.exchange ha hb hc hd l e f
    exact ⟨_, ⟨_, u, rfl⟩, _, ⟨_, w, rfl⟩, he⟩
  intro a ha b hb c hc d hd
  exact Set.Subset.antisymm (sub a b c d ha hb hc hd) (sub a b d c ha hb hd hc)

theorem Model.symm (N : Model α V) (l : Lengths V) (a b : α) :
    N.data l a b = N.data l b a := by
  ext x
  exact ⟨fun ⟨_, p, he⟩ => ⟨_, p.symm, he⟩, fun ⟨_, p, he⟩ => ⟨_, p.symm, he⟩⟩

theorem Model.Split.balanced [DecidableEq α] (h : N.Split Y A) (l : Lengths V) :
    Balanced (N.data l) A (Y \ A) := by
  rcases h.oriented with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
  · exact hc.controls.balanced l
  intro a ha b hb c h' d h''
  have he := hc.controls.balanced l c h' d h'' a ha b hb
  rw [N.symm l c a, N.symm l d b, N.symm l c b, N.symm l d a] at he
  rw [he]
  ext z
  exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.trans (add_comm x y)⟩,
    fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.trans (add_comm x y)⟩⟩

end PairwiseBlob.Network
