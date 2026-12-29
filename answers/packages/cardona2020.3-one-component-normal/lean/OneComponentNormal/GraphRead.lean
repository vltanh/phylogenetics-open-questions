module

public import OneComponentNormal.Nodes

@[expose] public noncomputable section

namespace OneComponentNormal.Network

open Core
variable {X : Finset ℕ} {k : ℕ} {G H : Network X k} {f g : G.V → Core}

theorem root_mem (G : Network X k) : G.root ∈ G.verts := by
  rw [← G.incoming]
  exact Multiset.mem_add.mpr (Or.inl (by simp))

theorem child_mem {v w : G.V} (hv : v ∈ G.verts) (hw : w ∈ G.kids v) : w ∈ G.verts := by
  rw [← G.incoming]
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_bind.mpr ⟨v, hv, hw⟩))

theorem downward {P : G.V → Prop}
    (step : ∀ v ∈ G.verts, (∀ w ∈ G.kids v, P w) → P v) (v : G.V) (hv : v ∈ G.verts) :
    P v := by
  suffices h : ∀ n, ∀ u ∈ G.verts, G.rank u < n → P u from h _ v hv (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u hu h
    apply step u hu
    intro w hw
    have := G.acyclic u hu w hw
    exact ih w (child_mem hu hw) (by omega)

theorem bound (S : Multiset G.V) : ∃ n, ∀ v ∈ S, G.rank v < n := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons v s ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨G.rank v + n + 1, ?_⟩
    intro w hw
    rcases Multiset.mem_cons.mp hw with rfl | hw
    · omega
    · have := hn _ hw
      omega

/-- `lem:read` Every adjacency table admits a reading by core terms. -/
theorem exists_read (G : Network X k) : ∃ f, G.Read f := by
  classical
  let row (f : G.V → Core) (v : G.V) (t : Core) : Prop :=
    t.children = (G.kids v).map f ∧ t.hybrids = G.hyb v ∧ t.taxa = G.tips v
  have make (f : G.V → Core) (v : G.V) : ∃ t, v ∈ G.verts → row f v t := by
    by_cases hv : v ∈ G.verts
    · rcases G.degree v hv with ⟨x, ht, hh, hc⟩ | ⟨x, w, ht, hh, hc⟩ | ⟨a, b, ht, hh, hc⟩
      · exact ⟨leaf x, fun _ => by simp [row, children, hybrids, taxa, ht, hh, hc]⟩
      · exact ⟨mark x (f w), fun _ => by simp [row, children, hybrids, taxa, ht, hh, hc]⟩
      · exact ⟨fork (f a) (f b), fun _ => by simp [row, children, hybrids, taxa, ht, hh, hc]⟩
    · exact ⟨leaf 0, fun h => (hv h).elim⟩
  obtain ⟨n, hn⟩ := bound (G := G) G.verts
  suffices h : ∃ f : G.V → Core, ∀ v ∈ G.verts, G.rank v < n → row f v (f v) by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun v hv => hf _ hv (hn _ hv)⟩
  clear hn
  induction n with
  | zero => exact ⟨fun _ => leaf 0, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    choose g hg using make f
    let u (v : G.V) := if G.rank v < n then f v else g v
    refine ⟨u, fun v hv h => ?_⟩
    have old : row f v (u v) := by
      unfold u
      split
      · exact hf v hv (by assumption)
      · exact hg v hv
    refine ⟨old.1.trans (Multiset.map_congr rfl ?_), old.2⟩
    intro w hw
    have := G.acyclic v hv w hw
    exact (ite_eq_left (by omega : G.rank w < n)).symm

theorem Read.normalize (h : G.Read f) : G.Read (Core.normalize ∘ f) := by
  intro v hv
  obtain ⟨hc, hh, ht⟩ := h v hv
  obtain ⟨h₁, h₂, h₃⟩ := normalize_row (f v)
  simp only [Function.comp_apply, h₁, h₂, h₃, hc, hh, ht, Multiset.map_map, and_self]

/-- Summing the vertex equations cancels every nonroot subtree. -/
theorem Read.nodes_eq (h : G.Read f) : (f G.root).nodes = G.verts.map f := by
  have one : G.verts.bind (fun v => (f v).nodes) =
      G.verts.map f + (G.verts.bind G.kids).bind (fun v => (f v).nodes) := by
    rw [← Multiset.bind_singleton, Multiset.bind_assoc, ← Multiset.bind_add]
    refine Multiset.bind_congr fun v hv => ?_
    rw [nodes_expand, (h v hv).1, Multiset.bind_map]
  refine add_right_cancel (b := (G.verts.bind G.kids).bind (fun v => (f v).nodes)) ?_
  rw [← one]
  exact (show (f G.root).nodes + (G.verts.bind G.kids).bind (fun v => (f v).nodes) =
      ({G.root} + (G.verts.bind G.kids)).bind (fun v => (f v).nodes) by
        rw [Multiset.add_bind, Multiset.singleton_bind]).trans (by rw [G.incoming])

theorem Read.leaves (h : G.Read f) : (f G.root).leaves = (X \ G.D).val := by
  rw [← nodes_taxa, h.nodes_eq, Multiset.bind_map, ← G.labels]
  exact Multiset.bind_congr fun v hv => (h v hv).2.2

theorem Read.marks (h : G.Read f) : (f G.root).marks = G.D.val + G.D.val := by
  rw [← nodes_hybrids, h.nodes_eq, Multiset.bind_map, ← G.retics]
  exact Multiset.bind_congr fun v hv => (h v hv).2.1

theorem Read.injective (h : G.Read f) :
    ∀ v ∈ G.verts, ∀ w ∈ G.verts, f v = f w → v = w := by
  rw [← Multiset.nodup_map_iff_inj_on G.distinct, ← h.nodes_eq]
  exact nodes_nodup (by rw [h.leaves]; exact Finset.nodup _)

end OneComponentNormal.Network
