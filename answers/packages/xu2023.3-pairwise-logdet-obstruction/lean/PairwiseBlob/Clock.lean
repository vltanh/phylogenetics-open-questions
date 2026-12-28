module

public import PairwiseBlob.Balance

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

variable {h : V → ℝ} {C : V → Prop} {τ ε : ℝ} {D D' : Distances α}

theorem Clock.length (k : Clock N l h) (p : Leg N.toDAG x y P E) :
    total l E = h x - h y := by
  induction p with
  | base => simp [total]
  | @step v w Q F p e ih =>
    have hn : (v,w) ∉ F := by
      intro hm
      exact (Nat.not_le_of_lt (N.rises e)) (p.walk.ranks (p.arc hm).2.2.1).2.1
    unfold total at *
    rw [sum_insert hn, k.edge e, ih]
    linarith

theorem Clock.down (k : Clock N l h) (p : Reaches N.toDAG x y) : h y ≤ h x := by
  obtain ⟨_, p⟩ := p
  induction p with
  | base => exact le_rfl
  | step _ e ih => exact (k.mono e).trans ih

theorem Clock.value (k : Clock N l h) (p : Leg N.toDAG x (N.taxon a) P E)
    (q : Leg N.toDAG x (N.taxon b) Q F) (hs : ∀ z ∈ P, z ∈ Q → z = x) :
    total l (E ∪ F) = 2 * h x := by
  rw [total_union _ (p.fork q hs), k.length p, k.length q, k.leaves a, k.leaves b]
  linarith

theorem Clock.record (k : Clock N l h) (p : Walk N.toDAG x (N.taxon a) P)
    (q : Walk N.toDAG x (N.taxon b) Q) (hs : ∀ z ∈ P, z ∈ Q → z = x) :
    2 * h x ∈ N.data l a b := by
  obtain ⟨_, e⟩ := p.enrich
  obtain ⟨_, f⟩ := q.enrich
  exact ⟨_, ⟨_, _, _, _, _, e, f, hs, rfl⟩, (k.value e f hs).symm⟩

theorem Cut.lower (hc : Cut N Y A B C u v) (k : Clock N l h)
    (hg : BridgesAbove N l Y τ) : Lower (N.data l) A B (2*τ) := by
  rintro a ha b hb hn c hc' d hd
    _ ⟨_, ⟨t, _, _, _, _, p, q, hs, rfl⟩, rfl⟩
    _ ⟨_, ⟨s, _, _, _, _, p', q', hs', rfl⟩, rfl⟩
  have ha' : N.Active Y (N.taxon a) := ⟨a, (hc.yes _ ha).1, .refl _ _⟩
  have hb' : N.Active Y (N.taxon b) := ⟨b, (hc.yes _ hb).1, .refl _ _⟩
  have ht : C t := by
    by_contra hno
    have hv := hs v (hc.through p.walk ha' hno (hc.yes _ ha).2).1
      (hc.through q.walk hb' hno (hc.yes _ hb).2).1
    exact hno (hv ▸ hc.inside)
  obtain ⟨_, r⟩ := N.root_reaches t
  have hv := (hc.through r (ha'.mono ⟨_, p.walk⟩) hc.root ht).1
  have hvt := r.suffix_path hv
  have htail : ∀ a, v ≠ N.taxon a := by
    intro z hz
    have hva := hvt.trans ⟨_, p.walk⟩
    have hvb := hvt.trans ⟨_, q.walk⟩
    rw [hz] at hva hvb
    exact hn ((Model.terminal_eq hva).symm.trans (Model.terminal_eq hvb))
  have cn : ¬(C u ↔ C v) := fun e => hc.outside (e.mpr hc.inside)
  have hu := hg C ⟨u, v, hc.edge, hc.active, cn, hc.only⟩ u v hc.edge hc.active cn htail
  rw [k.edge hc.edge] at hu
  have hs₁ := k.down (p'.walk.prefix_path (hc.mixed hc' hd p'.walk q'.walk).2)
  have hs₂ := k.down hvt
  rw [k.value p q hs, k.value p' q' hs']
  linarith

theorem Joined.origin (jp : Joined N P u) (ha : N.taxon a ∈ P)
    (hc : N.taxon c ∈ P) :
    ∃ t L R, Walk N.toDAG t (N.taxon a) L ∧ Walk N.toDAG t (N.taxon c) R ∧
      (∀ z ∈ L, z ∈ R → z = t) ∧ L ⊆ P := by
  obtain ⟨_, p, hp⟩ := jp.walk ha
  obtain ⟨_, q, _⟩ := jp.walk hc
  obtain ⟨_, _, _, l, r, hs, hl, _⟩ := meet_last p q
  exact ⟨_, _, _, l, r, hs, hl.trans hp⟩

theorem Lower.separated (hw : Lower (N.data l) A B 0) (k : Clock N l h) :
    Separated N A B := by
  rintro P Q u v ⟨⟨a, ha, hp⟩, c, hc, hp'⟩ ⟨⟨b, hb, hq⟩, d, hd, hq'⟩ jp jq hdis
  have hn : a ≠ b := fun h => disjoint_left.mp hdis hp (h.symm ▸ hq)
  obtain ⟨x, X, _, p, p', hs, hl⟩ := jp.origin hp hp'
  obtain ⟨y, Y, _, q, q', hs', hr⟩ := jq.origin hq hq'
  obtain ⟨_, r⟩ := N.root_reaches x
  obtain ⟨_, s⟩ := N.root_reaches y
  obtain ⟨t, _, _, f, g, hf, hf', hg'⟩ := meet_last (r.append p) (s.append q)
  have hx := hw _ ha _ hb hn _ ha _ hc _ (k.record f g hf) _ (k.record p p' hs)
  have hy := hw _ ha _ hb hn _ hb _ hd _ (k.record f g hf) _ (k.record q q' hs')
  have ht : t ∈ X := (mem_union.mp (hf' f.src)).resolve_left fun ht => by
    have := k.down (r.suffix_path ht)
    linarith
  have ht' : t ∈ Y := (mem_union.mp (hg' g.src)).resolve_left fun ht => by
    have := k.down (s.suffix_path ht)
    linarith
  exact disjoint_left.mp hdis (hl ht) (hr ht')

omit [DecidableEq V] in
theorem Lower.transport (hw : Lower D A B τ) (he : Close D' D ε) :
    Lower D' A B (τ - 2*ε) := by
  intro a ha b hb hn c hc d hd x hx y hy
  obtain ⟨x', hx', he₁⟩ := he _ _ _ hx
  obtain ⟨y', hy', he₂⟩ := he _ _ _ hy
  have := hw _ ha _ hb hn _ hc _ hd _ hx' _ hy'
  rw [abs_le] at he₁ he₂
  linarith

variable [DecidableEq α] [Fintype V]

theorem split_iff_clock_noisy (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (k : Clock N l h) (hg : BridgesAbove N l Y (2*ε))
    (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    N.Split Y A ↔ Lower D A (Y \ A) (2*ε) ∨ Lower D (Y \ A) A (2*ε) := by
  have hcalc : 2 * (2 * ε) - 2 * ε = 2 * ε := by linarith
  constructor
  · intro h
    rcases h.oriented with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
    · left; simpa only [hcalc] using (hc.lower k hg).transport hd
    right; simpa only [hcalc] using (hc.lower k hg).transport hd
  rintro (hl | hl)
  · have ht := hl.transport he
    rw [sub_self] at ht
    exact split_of_separated hs ha hb (ht.separated k)
  have ht := hl.transport he
  rw [sub_self] at ht
  have hsep := ht.separated k
  refine split_of_separated hs ha hb ?_
  intro P Q u v p q jp jq
  exact hsep ⟨p.2, p.1⟩ ⟨q.2, q.1⟩ jp jq

theorem split_iff_clock (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (k : Clock N l h) (hg : BridgesAbove N l Y 0) :
    N.Split Y A ↔ Lower (N.data l) A (Y \ A) 0 ∨ Lower (N.data l) (Y \ A) A 0 := by
  have hz : Close (N.data l) (N.data l) 0 := fun _ _ x hx => ⟨x, hx, by simp⟩
  simpa only [mul_zero] using split_iff_clock_noisy hs ha hb k (by simpa using hg) hz hz

end PairwiseBlob.Network
