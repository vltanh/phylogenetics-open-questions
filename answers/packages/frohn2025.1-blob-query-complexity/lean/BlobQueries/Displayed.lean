module

public import BlobQueries.GraphDefs
public import BlobQueries.Routes
public import BlobQueries.Consensus

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V} {σ : Switch N}

instance (N : Model α V) : Nonempty (Switch N) := by
  classical
  refine ⟨⟨fun v => if h : v ≠ N.root then (N.incoming v h).choose else v,
    fun v hv => ?_⟩⟩
  simpa [hv] using (N.incoming v hv).choose_spec

theorem Switch.root_reaches (σ : Switch N) (v : V) :
    Reaches σ.graph N.root v := by
  induction n : N.rank v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = N.root
    · subst v; exact .refl _ _
    have he := σ.valid v hv
    have hx := ih _ (by have := N.rises he; omega) (σ.parent v) rfl
    exact hx.trans (.single ⟨he, rfl⟩)

theorem Switch.forget (h : Walk σ.graph u v P) : Walk N.toDAG u v P := by
  induction h with
  | base => exact .base _
  | step _ e ih => exact ih.step e.1

theorem Model.root_reaches (N : Model α V) (v : V) :
    Reaches N.toDAG N.root v := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Switch N))
  obtain ⟨_, h⟩ := σ.root_reaches v
  exact ⟨_, Switch.forget h⟩

theorem Switch.down (hv : Reaches σ.graph u v) (e : σ.graph.edge x v) (hn : v ≠ u) :
    Reaches σ.graph u x := by
  obtain ⟨_, h⟩ := hv
  cases h with
  | base => exact (hn rfl).elim
  | step q d =>
    rw [e.2, ← d.2]
    exact ⟨_, q⟩

theorem Switch.comparable (hu : Reaches σ.graph u w) (hv : Reaches σ.graph v w) :
    Reaches σ.graph u v ∨ Reaches σ.graph v u := by
  obtain ⟨_, h⟩ := hu
  induction h with
  | base => exact .inr hv
  | @step x y _ q e ih =>
    by_cases he : y = v
    · exact .inl (he ▸ (show Reaches σ.graph u y from ⟨_, q.step e⟩))
    exact ih (Switch.down hv e he)

theorem Switch.rooted_leaf (σ : Switch N) (a b : α) :
    Reaches σ.graph (N.taxon a) (N.taxon b) ↔ b = a := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ Reaches.refl _ _⟩
  by_contra ne
  obtain ⟨x, e, _⟩ := h.first (N.injective.ne (Ne.symm ne))
  exact N.terminal a x e.1

variable [DecidableEq α] [Fintype α]

def Switch.clade (σ : Switch N) (v : V) : Finset α := by
  classical
  exact Finset.univ.filter fun a => Reaches σ.graph v (N.taxon a)

omit [DecidableEq α] in
@[simp] theorem Switch.mem_clade {a : α} : a ∈ σ.clade v ↔ Reaches σ.graph v (N.taxon a) := by
  classical
  simp [Switch.clade]

omit [DecidableEq α] in
theorem Switch.related (σ : Switch N) (u v : V) {a : α}
    (hu : a ∈ σ.clade u) (hv : a ∈ σ.clade v) :
    σ.clade u ⊆ σ.clade v ∨ σ.clade v ⊆ σ.clade u := by
  rcases Switch.comparable (Switch.mem_clade.mp hu) (Switch.mem_clade.mp hv) with h | h
  · exact .inr fun _ hz => Switch.mem_clade.mpr (h.trans (Switch.mem_clade.mp hz))
  · exact .inl fun _ hz => Switch.mem_clade.mpr (h.trans (Switch.mem_clade.mp hz))

variable [Fintype V]

def Switch.sides (σ : Switch N) : Finset (Finset α) :=
  (univ.image σ.clade) ∪ (univ.image fun v => univ \ σ.clade v)

theorem Switch.shape {A : Finset α} : A ∈ σ.sides ↔
    ∃ v, A = σ.clade v ∨ A = univ \ σ.clade v := by
  simp [Switch.sides, exists_or, eq_comm]

omit [Fintype V] in
theorem Switch.mixed {a b : α}
    (ha : a ∈ σ.clade u) (ha' : a ∈ univ \ σ.clade v) (hb : b ∉ σ.clade u)
    (hb' : b ∉ univ \ σ.clade v) : σ.clade u ⊆ univ \ σ.clade v := by
  intro z hz
  refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
  rcases σ.related _ _ hz h with sub | sub
  · exact (mem_sdiff.mp ha').2 (sub ha)
  · have hv : b ∈ σ.clade v := by simpa using hb'
    exact hb (sub hv)

def Switch.tree (σ : Switch N) : Consensus.Tree α where
  sides := σ.sides
  leaf a := Switch.shape.mpr ⟨N.taxon a, .inl (by ext b; simp [σ.rooted_leaf])⟩
  opposite S hs := by
    obtain ⟨v, rfl | rfl⟩ := Switch.shape.mp hs
    · exact ⟨_, Switch.shape.mpr ⟨v, .inr rfl⟩, by simp⟩
    · exact ⟨_, Switch.shape.mpr ⟨v, .inl rfl⟩, by simp⟩
  nested {A B} hs ht {a b} ha ha' hb hb' := by
    obtain ⟨u, rfl | rfl⟩ := Switch.shape.mp hs <;>
      obtain ⟨v, rfl | rfl⟩ := Switch.shape.mp ht
    · exact σ.related u v ha ha'
    · exact .inl (Switch.mixed ha ha' hb hb')
    · exact .inr (Switch.mixed ha' ha hb' hb)
    · have hbu : b ∈ σ.clade u := by simpa using hb
      have hbv : b ∈ σ.clade v := by simpa using hb'
      rcases σ.related u v hbu hbv with h | h
      · exact .inr (sdiff_subset_sdiff (Subset.refl _) h)
      · exact .inl (sdiff_subset_sdiff (Subset.refl _) h)

def Model.family (N : Model α V) : Switch N → Consensus.Tree α := Switch.tree

theorem common_iff_cut (N : Model α V) (Y A : Finset α) :
    N.Common Y A ↔ Consensus.Cut N.family Y A := by
  constructor
  · rintro ⟨hs, hp, hn, h⟩
    refine ⟨hs, hp, hn, fun σ => ?_⟩
    obtain ⟨v, hv | hv⟩ := h σ
    · exact ⟨_, Switch.shape.mpr ⟨v, .inl rfl⟩, fun a ha => Switch.mem_clade.trans (hv a ha)⟩
    · exact ⟨_, Switch.shape.mpr ⟨v, .inr rfl⟩, fun a ha => by simp [hv a ha]⟩
  · intro h
    refine ⟨h.sub, h.pos, h.neg, fun σ => ?_⟩
    obtain ⟨S, hs, hw⟩ := h.evidence σ
    obtain ⟨v, rfl | rfl⟩ := Switch.shape.mp (show S ∈ σ.sides from hs)
    · exact ⟨v, .inl fun a ha => Switch.mem_clade.symm.trans (hw a ha)⟩
    · refine ⟨v, .inr fun a ha => ?_⟩
      rw [← hw a ha]
      simp

end BlobQueries.Network
