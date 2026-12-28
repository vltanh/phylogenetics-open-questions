module

public import PairwiseBlob.Crossing
public import PairwiseBlob.SelectionDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {α V : Type} [DecidableEq V] {G : DAG V} {N : Model α V}
variable {u v w x y z : V} {P Q R : Finset V} {E F U W : Arcs V}
variable {a b c d : α} {A B Y : Finset α} {l : Lengths V}

theorem Model.terminal_eq (r : Reaches N.toDAG (N.taxon a) (N.taxon b)) : a = b := by
  by_contra h
  obtain ⟨_, e, _⟩ := r.first (N.injective.ne h)
  exact N.terminal _ _ e

theorem intrusion (h : Disjoint P Q) (ha : N.taxon a ∈ P) (hd : N.taxon d ∈ Q)
    (hac : a ≠ c) (hdb : d ≠ b) (e : Trek N.toDAG (N.taxon a) (N.taxon c) E)
    (f : Trek N.toDAG (N.taxon b) (N.taxon d) F)
    (pe : ∀ i ∈ E, i.1 ∈ P ∧ i.2 ∈ P)
    (pf : ∀ i ∈ F, i.1 ∈ Q ∧ i.2 ∈ Q)
    (p : Trek N.toDAG (N.taxon a) (N.taxon d) U) (W : Arcs V) :
    Intrusion N E F U W := by
  by_contra hn
  refine disjoint_left.mp h ((p.colour (C := (· ∈ P)) ?_).mp ha) hd
  intro i hi
  have hm : i ∈ E ∪ F := by
    by_contra hm
    refine hn ⟨i, ⟨(p.arc hi).1, ?_⟩, mem_union_left _ hi, hm⟩
    intro t ht
    have hi' := p.arc hi
    rw [ht] at hi'
    rcases hi'.2 with r | r
    · have he := Model.terminal_eq r
      subst t
      apply hm
      exact mem_union_left _ (show i ∈ E by
        convert e.pendant hac hi'.1 using 1
        exact Prod.ext rfl ht)
    have he := Model.terminal_eq r
    subst t
    apply hm
    exact mem_union_right _ (show i ∈ F by
      convert f.symm.pendant hdb hi'.1 using 1
      exact Prod.ext rfl ht)
  rcases mem_union.mp hm with he | hf
  · exact iff_of_true (pe _ he).1 (pe _ he).2
  exact iff_of_false (fun hi => disjoint_left.mp h hi (pf _ hf).1)
    (fun hi => disjoint_left.mp h hi (pf _ hf).2)

variable {D D' : Distances α} {τ ε : ℝ}

omit [DecidableEq V] in
theorem Balanced.test (h : Balanced D A B) : Test D A B 0 := by
  intro a ha b hb c hc d hd x hx y hy
  have hp : x + y ∈ sumset (D a c) (D b d) := ⟨_, hx, _, hy, rfl⟩
  rw [h a ha b hb c hc d hd] at hp
  obtain ⟨u, hu, w, hw, he⟩ := hp
  exact ⟨_, hu, _, hw, by rw [he, sub_self, abs_zero]⟩

omit [DecidableEq V] in
theorem PairTest.transport (h : PairTest D τ a b c d) (hd : Close D D' ε) (he : Close D' D ε) :
    PairTest D' (τ + 4*ε) a b c d := by
  intro x hx y hy
  obtain ⟨x', hx', he₁⟩ := he _ _ _ hx
  obtain ⟨y', hy', he₂⟩ := he _ _ _ hy
  obtain ⟨u, hu, w, hw, he₃⟩ := h _ hx' _ hy'
  obtain ⟨u', hu', he₄⟩ := hd _ _ _ hu
  obtain ⟨w', hw', he₅⟩ := hd _ _ _ hw
  refine ⟨_, hu', _, hw', ?_⟩
  rw [abs_le] at *
  constructor <;> linarith


omit [DecidableEq V] in
theorem Test.transport (h : Test D A B τ) (hd : Close D D' ε) (he : Close D' D ε) :
    Test D' A B (τ + 4*ε) :=
  fun _ ha _ hb _ hc _ hd' => PairTest.transport (h _ ha _ hb _ hc _ hd') hd he

theorem disjoint_reject (g : Gap N l τ) (hac : a ≠ c) (hdb : d ≠ b)
    (hp : N.taxon a ∈ P) (hp' : N.taxon c ∈ P) (hq : N.taxon b ∈ Q) (hq' : N.taxon d ∈ Q)
    (jp : Joined N P u) (jq : Joined N Q v) (hd : Disjoint P Q) :
    ¬PairTest (N.data l) τ a b c d := by
  intro h
  obtain ⟨E, e, pe⟩ := jp.trek hp hp'
  obtain ⟨F, f, pf⟩ := jq.trek hq hq'
  obtain ⟨_, ⟨U, p, rfl⟩, _, ⟨W, _, rfl⟩, he⟩ := h _ ⟨E, e, rfl⟩ _ ⟨F, f, rfl⟩
  exact (not_lt_of_ge he) (g E F U W (intrusion hd hp hq' hac hdb e f pe pf p W))

variable [DecidableEq α] [Fintype V]

theorem Test.split (h : Test (N.data l) A (Y \ A) τ) (g : Gap N l τ)
    (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty) : N.Split Y A := by
  apply split_of_separated hs ha hb
  rintro P Q u v ⟨⟨a, haa, hp⟩, c, hcc, hp'⟩ ⟨⟨b, hbb, hq⟩, d, hdd, hq'⟩ jp jq hd
  have hac : a ≠ c := fun eq => (mem_sdiff.mp hcc).2 (eq ▸ haa)
  have hdb : d ≠ b := fun eq => (mem_sdiff.mp hdd).2 (eq.symm ▸ hbb)
  exact disjoint_reject g hac hdb hp hp' hq hq' jp jq hd (h a haa b hbb c hcc d hdd)

theorem split_iff_balanced (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (g : Gap N l 0) : N.Split Y A ↔ Balanced (N.data l) A (Y \ A) :=
  ⟨fun h => h.balanced l, fun h => h.test.split g hs ha hb⟩

theorem split_iff_noisy (hs : A ⊆ Y) (ha : A.Nonempty) (hb : (Y \ A).Nonempty)
    (g : Gap N l (8*ε)) (hd : Close D (N.data l) ε) (he : Close (N.data l) D ε) :
    N.Split Y A ↔ Test D A (Y \ A) (4*ε) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using (h.balanced l).test.transport he hd
  apply (h.transport hd he).split _ hs ha hb
  rwa [show 4 * ε + 4 * ε = 8 * ε by linarith]

end PairwiseBlob.Network
