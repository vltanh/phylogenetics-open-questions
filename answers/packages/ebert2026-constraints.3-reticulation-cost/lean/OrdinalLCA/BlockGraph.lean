module

public import OrdinalLCA.BlockLca
public import OrdinalLCA.Compact

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

variable {m : ℕ} (e : V G ≃ Fin m)

lemma preserves_root (hs : sound G) (hr : rooted G.E) : rooted (translate e) := by
  obtain ⟨r, h⟩ := hr
  refine ⟨old e r, fun v => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective v
  cases a with
  | inl a => exact (inherits e hs).mpr (h a)
  | inr p =>
    obtain ⟨y, hy⟩ := p.property.1
    exact (Below.edge ((cross e).mpr (at_hub hy))).trans ((inherits e hs).mpr (h y))

lemma hub_branch (p : Hub G) :
    2 ≤ indegree (translate e) (e (.inr p)) ∧ 0 < outdegree (translate e) (e (.inr p)) := by
  obtain ⟨a, ha⟩ := p.property.1
  obtain ⟨b, hb, hn⟩ := different p a
  obtain ⟨x, hx⟩ := p.property.2.2
  constructor
  · exact one_lt_card.mpr ⟨old e b, mem_filter.mpr ⟨mem_univ _, (cross e).mpr (at_hub hb)⟩,
      old e a, mem_filter.mpr ⟨mem_univ _, (cross e).mpr (at_hub ha)⟩, fun h => hn (inj e h)⟩
  · exact card_pos.mpr ⟨old e x, mem_filter.mpr ⟨mem_univ _, (cross e).mpr (.inr (.inl hx))⟩⟩

lemma old_leaf (hs : sound G) (hx : outdegree G.E x = 0) :
    outdegree (translate e) (old e x) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
  obtain ⟨b, rfl⟩ := e.surjective v
  have he := (cross e).mp (mem_filter.mp hv).2
  have hex : ∃ t, visible G t b := by
    cases b with
    | inl z => exact ⟨z, Below.refl _⟩
    | inr p =>
      obtain ⟨y, hy⟩ := p.property.2.2
      exact ⟨y, fun a ha => (pred_iff.mp (show a ∈ predecessors G p.val.1 y
        by rw [← hy]; exact ha)).2⟩
  obtain ⟨t, ht⟩ := hex
  cases b with
  | inl y =>
    have hlt := gate_arc hs he x (mem_singleton_self _)
    exact hlt.2 (hlt.1.leaf hx)
  | inr p =>
    have hlt := ht x ((hub_arc he).1 (mem_singleton_self _))
    exact hlt.2 (hlt.1.leaf hx)

lemma old_branch (hs : sound G) (hx : outdegree G.E x ≠ 0) :
    2 ≤ outdegree (translate e) (old e x) := by
  rw [← hs.2.2.2 x hx]
  refine card_le_card_of_injOn (old e) ?_ (inj e).injOn
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, (cross e).mpr (.inr (.inr hb))⟩

lemma routing_model {X P : Type} (Q : Problem X P) (label : X ↪ Fin n)
    (hs : sound G) (h : network Q G.E label)
    (he : ∀ a b, tier G a < tier G b → e a < e b) :
    network Q (translate e) (relabel e label) ∧ phylo (translate e) := by
  refine ⟨⟨is_ordered e hs he, preserves_root e hs h.2.1, ?_, conform e hs Q label h.2.2.2⟩, ?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨a, rfl⟩ := e.surjective v
      cases a with
      | inl a =>
        have ha : outdegree G.E a = 0 := by
          by_contra hn
          have := old_branch e hs hn
          change outdegree (translate e) (old e a) = 0 at hv
          omega
        obtain ⟨z, hz⟩ := (h.2.2.1 a).mp ha
        exact ⟨z, congrArg (old e) hz⟩
      | inr p => exact False.elim ((hub_branch e p).2.ne' hv)
    · rintro ⟨z, rfl⟩
      exact old_leaf e hs ((h.2.2.1 _).mpr ⟨z, rfl⟩)
  · intro v hv
    obtain ⟨a, rfl⟩ := e.surjective v
    cases a with
    | inr p => exact (hub_branch e p).1
    | inl a =>
      change outdegree (translate e) (old e a) = 1 at hv
      by_cases ha : outdegree G.E a = 0
      · rw [old_leaf e hs ha] at hv
        contradiction
      have := old_branch e hs ha
      omega

lemma setup (E : Edges n) (top : Topological E) (hd : ∀ v, outdegree E v ≠ 1)
    (b : Fin n → Fin k) :
    ∃ f, sound ⟨E, b, f⟩ := by
  let children := fun a => univ.filter fun v => E a v = true
  have keep (a : Fin n) : ∃ F : Finset (Fin n), F ⊆ children a ∧ F.card ≤ 2 ∧
      (outdegree E a ≠ 0 → F.card = 2) := by
    by_cases h : outdegree E a = 0
    · exact ⟨∅, empty_subset _, by simp, fun hn => (hn h).elim⟩
    have h2 : 2 ≤ (children a).card := by
      change 2 ≤ outdegree E a
      have := hd a
      omega
    obtain ⟨F, hf, hc⟩ := exists_subset_card_eq h2
    exact ⟨F, hf, hc.le, fun _ => hc⟩
  choose f hf hl hh using keep
  refine ⟨f, top, hl, ?_, hh⟩
  intro a x hx
  have he := (mem_filter.mp (hf a hx)).2
  exact ⟨Below.edge he, (top _ _ he).ne'⟩

end Routing
end OrdinalLCA
