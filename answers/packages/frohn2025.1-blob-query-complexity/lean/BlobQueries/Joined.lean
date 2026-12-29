module

public import BlobQueries.Boundary

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V} {σ : Switch N}

def Joined (N : Model α V) (P : Finset V) (t : V) :=
  ∀ z ∈ P, z ≠ t → ∃ y ∈ P, N.edge y z

def Stays (σ : Switch N) (P : Finset V) (t : V) :=
  ∀ z ∈ P, z ≠ t → ∃ y ∈ P, σ.graph.edge y z

theorem joined_arms (p : Walk N.toDAG u x P) (q : Walk N.toDAG u y Q) :
    Joined N (P ∪ Q) u := by
  intro z hz hn
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨a, ha, e⟩ := p.previous hz hn
    exact ⟨_, mem_union_left _ ha, e⟩
  obtain ⟨a, ha, e⟩ := q.previous hz hn
  exact ⟨_, mem_union_right _ ha, e⟩

theorem Joined.switch (h : Joined N P u) (g : Joined N Q v) (hd : Disjoint P Q) :
    ∃ σ : Switch N, Stays σ P u ∧ Stays σ Q v := by
  have ex (z : V) : ∃ y, (z ≠ N.root → N.edge y z) ∧
      (z ∈ P → z ≠ u → y ∈ P ∧ N.edge y z) ∧
      (z ∈ Q → z ≠ v → y ∈ Q ∧ N.edge y z) := by
    by_cases hp : z ∈ P ∧ z ≠ u
    · obtain ⟨y, hy, e⟩ := h z hp.1 hp.2
      exact ⟨y, fun _ => e, fun _ _ => ⟨hy, e⟩,
        fun hz _ => (disjoint_left.mp hd hp.1 hz).elim⟩
    by_cases hq : z ∈ Q ∧ z ≠ v
    · obtain ⟨y, hy, e⟩ := g z hq.1 hq.2
      exact ⟨y, fun _ => e, fun hz hn => (hp ⟨hz, hn⟩).elim, fun _ _ => ⟨hy, e⟩⟩
    obtain ⟨τ⟩ := (inferInstance : Nonempty (Switch N))
    exact ⟨τ.parent z, τ.valid z, fun hz hn => (hp ⟨hz, hn⟩).elim,
      fun hz hn => (hq ⟨hz, hn⟩).elim⟩
  let τ : Switch N := ⟨fun z => (ex z).choose, fun z => (ex z).choose_spec.1⟩
  refine ⟨τ, ?_, ?_⟩
  · intro z hz hn
    obtain ⟨hy, he⟩ := (ex z).choose_spec.2.1 hz hn
    exact ⟨_, hy, he, rfl⟩
  intro z hz hn
  obtain ⟨hy, he⟩ := (ex z).choose_spec.2.2 hz hn
  exact ⟨_, hy, he, rfl⟩

theorem Stays.uniform (h : Stays σ P u) (hv : v ∉ P) (hz : z ∈ P) :
    Reaches σ.graph v z ↔ Reaches σ.graph v u := by
  induction n : N.rank z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hn : z = u
    · rw [hn]
    obtain ⟨y, hy, e⟩ := h z hz hn
    have hne : z ≠ v := fun eq => hv (eq ▸ hz)
    rw [← ih _ (by have := N.rises e.1; omega) hy rfl]
    exact ⟨fun p => Switch.down p e hne, fun p => p.trans (.single e)⟩

variable {Y A B : Finset α}

def Mixed (N : Model α V) (A B : Finset α) (P : Finset V) :=
  (∃ a ∈ A, N.taxon a ∈ P) ∧ ∃ b ∈ B, N.taxon b ∈ P

theorem Mixed.meet {A B : Finset α}
    (hp : Mixed N A B P) (hq : Mixed N A B Q)
    (jp : Joined N P u) (jq : Joined N Q v)
    (hsep : ∀ σ : Switch N, ∃ t, ∀ a ∈ A, ∀ b ∈ B,
      ¬(Reaches σ.graph t (N.taxon a) ↔ Reaches σ.graph t (N.taxon b))) :
    ¬Disjoint P Q := by
  intro hd
  obtain ⟨τ, stp, stq⟩ := jp.switch jq hd
  obtain ⟨t, ht⟩ := hsep τ
  have enters {R : Finset V} {w : V} (hm : Mixed N A B R) (hs : Stays τ R w) :
      t ∈ R := by
    by_contra hn
    obtain ⟨⟨a, ha, hpa⟩, b, hb, hpb⟩ := hm
    exact ht a ha b hb ((hs.uniform hn hpa).trans (hs.uniform hn hpb).symm)
  exact disjoint_left.mp hd (enters hp stp) (enters hq stq)

end BlobQueries.Network
