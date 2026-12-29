module

public import OneComponentNormal.GraphRead

@[expose] public noncomputable section

namespace OneComponentNormal.Network

open Core
variable {X : Finset ℕ} {k : ℕ} {G H : Network X k} {f g : G.V → Core}

open Relation

theorem Read.reach (h : G.Read f) (v : G.V) (hv : v ∈ G.verts) (x : ℕ) :
    x ∈ (f v).marks ↔ ∃ w, ReflTransGen G.Edge v w ∧ x ∈ G.hyb w := by
  refine downward (G := G) (P := fun a => x ∈ (f a).marks ↔
    ∃ w, ReflTransGen G.Edge a w ∧ x ∈ G.hyb w) ?_ v hv
  intro a ha ih
  rw [marks_expand, (h a ha).2.1, (h a ha).1, Multiset.mem_add,
    Multiset.bind_map, Multiset.mem_bind]
  constructor
  · rintro (hx | ⟨b, hb, hx⟩)
    · exact ⟨a, .refl, hx⟩
    · obtain ⟨w, hw, hwx⟩ := (ih b hb).mp hx
      exact ⟨w, .head hb hw, hwx⟩
  · rintro ⟨w, hw, hx⟩
    rcases hw.cases_head with rfl | ⟨b, hb, hbw⟩
    · exact Or.inl hx
    · exact Or.inr ⟨b, hb, (ih b hb).mpr ⟨w, hbw, hx⟩⟩

/-- `lem:paths` Strict parent reachability is equivalent to the forbidden mark pattern. -/
theorem normal_read_iff {X : Finset ℕ} {k : ℕ} {G : Network X k} {f : G.V → Core}
    (h : G.Read f) : G.Normal ↔ (f G.root).Normal := by
  rw [normal_nodes, h.nodes_eq]
  constructor
  · intro hn t ht x hx c hc hxc
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ht
    rw [(h v hv).1] at hc
    rw [(h v hv).2.1] at hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨w, hw, hwx⟩ := (h.reach a (child_mem hv ha) x).mp hxc
    exact hn v hv x hx w (.head' ha hw) hwx
  · intro hn v hv x hx w hw hwx
    obtain ⟨a, ha, haw⟩ := TransGen.head'_iff.mp hw
    have h₁ : f v ∈ G.verts.map f := Multiset.mem_map.mpr ⟨v, hv, rfl⟩
    have h₂ : x ∈ (f v).hybrids := by rw [(h v hv).2.1]; exact hx
    have h₃ : f a ∈ (f v).children := by
      rw [(h v hv).1]
      exact Multiset.mem_map.mpr ⟨a, ha, rfl⟩
    exact hn _ h₁ x h₂ _ h₃ ((h.reach a (child_mem hv ha) x).mpr ⟨w, haw, hwx⟩)

theorem Read.canonical (h : G.Read f) (hc : (f G.root).Canonical) (v : G.V) (hv : v ∈ G.verts) :
    (f v).Canonical := by
  have down (t u : Core) (ht : t.Canonical) (hu : u ∈ t.nodes) : u.Canonical := by
    induction t with
    | leaf x =>
      simp only [nodes, Multiset.mem_singleton] at hu
      exact hu.symm ▸ ht
    | mark x t ih =>
      simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
      rcases hu with rfl | h'
      · exact ht
      · exact ih ht h'
    | fork a b ha hb =>
      simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
      rcases hu with rfl | h' | h'
      · exact ht
      · exact ha ht.2.1 h'
      · exact hb ht.2.2 h'
  apply down _ _ hc
  rw [h.nodes_eq]
  exact Multiset.mem_map.mpr ⟨v, hv, rfl⟩

theorem Read.unique (hf : G.Read f) (hg : G.Read g)
    (hc : (f G.root).Canonical) (hd : (g G.root).Canonical) :
    f G.root = g G.root := by
  refine downward (G := G) (P := fun v => f v = g v) ?_ _ G.root_mem
  intro v hv ih
  apply canonical_row (hf.canonical hc v hv) (hg.canonical hd v hv)
  · rw [(hf v hv).1, (hg v hv).1]
    exact Multiset.map_congr rfl ih
  · rw [(hf v hv).2.1, (hg v hv).2.1]
  · rw [(hf v hv).2.2, (hg v hv).2.2]

/-- `lem:read` Canonical readings exist on every network. -/
theorem canonical_read (G : Network X k) : ∃ f, G.Read f ∧ (f G.root).Canonical := by
  obtain ⟨f, hf⟩ := G.exists_read
  have hn : (f G.root).leaves.Nodup := by rw [hf.leaves]; exact Finset.nodup _
  exact ⟨_, hf.normalize, canonical_normalize hn⟩

end OneComponentNormal.Network
