module

public import OrdinalLCA.Restriction

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Restriction

variable {X P : Type} {n : ℕ} {E : Edges n} {label : X ↪ Fin n}

def adequate (E : Edges n) (label : X ↪ Fin n) (v : Fin n) : Prop :=
  (∃ a, label a = v) ∨ ∃ a b, a ≠ b ∧ Below E (label a) v ∧ Below E (label b) v

lemma adequate_minimal {a b : X} {v : Fin n} (h : minimal E (label a) (label b) v) :
    adequate E label v := by
  by_cases he : a = b
  · subst b
    exact .inl ⟨a, h.2.2 _ (Below.refl _) (Below.refl _) h.1⟩
  exact .inr ⟨a, b, he, h.1, h.2.1⟩

lemma appropriate_root [Nonempty X] (E : Edges n) (label : X ↪ Fin n) (hr : rooted E) :
    ∃ r, adequate E label r ∧ ∀ v, adequate E label v → Below E v r := by
  obtain ⟨r, h⟩ := hr
  by_cases he : ∃ a b : X, a ≠ b
  · obtain ⟨a, b, hab⟩ := he
    exact ⟨r, .inr ⟨a, b, hab, h _, h _⟩, fun v _ => h v⟩
  push Not at he
  let a := Classical.choice (inferInstance : Nonempty X)
  refine ⟨label a, .inl ⟨a, rfl⟩, fun v hv => ?_⟩
  rcases hv with ⟨b, rfl⟩ | ⟨b, c, hn, _⟩
  · rw [he a b]
    exact Below.refl _
  exact False.elim (hn (he b c))

lemma is_phylo {s : Finset (Fin n)} (small : X ↪ Fin s.card)
    (hs : ∀ a, index s (small a) = label a) (hgood : ∀ v ∈ s, adequate E label v)
    (hleaf : ∀ v, outdegree E v = 0 ↔ ∃ a, label a = v) :
    (∀ v, outdegree (graph E s) v = 0 ↔ ∃ a, small a = v) ∧ ∀ v, outdegree (graph E s) v ≠ 1 := by
  have hzero (a : X) : outdegree (graph E s) (small a) = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨h, hn⟩ := edge.mp (mem_filter.mp hv).2
    exact hn ((index s).injective (h.leaf ((hleaf _).mpr ⟨a, (hs a).symm⟩)))
  have htwo (v : Fin s.card) (hne : ¬∃ a, small a = v) : 1 < outdegree (graph E s) v := by
    have hn (a : X) : small a ≠ v := fun he => hne ⟨a, he⟩
    obtain h | ⟨a, b, hab, ha, hb⟩ := hgood _ (selected s v)
    · obtain ⟨a, he⟩ := h
      exact False.elim (hn a ((index s).injective ((hs a).trans he)))
    apply one_lt_card.mpr
    exact ⟨small a, mem_filter.mpr ⟨mem_univ _, edge.mpr ⟨(hs a).symm ▸ ha, hn a⟩⟩,
      small b, mem_filter.mpr ⟨mem_univ _, edge.mpr ⟨(hs b).symm ▸ hb, hn b⟩⟩,
      fun he => hab (small.injective he)⟩
  constructor
  · intro v
    constructor
    · intro h
      by_contra hn
      have := htwo v hn
      omega
    · rintro ⟨a, rfl⟩
      exact hzero a
  intro v hv
  by_cases he : ∃ a, small a = v
  · obtain ⟨a, rfl⟩ := he
    have := hzero a
    omega
  have := htwo v he
  omega

end Restriction

open Restriction in
lemma small_network {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) :
    ∃ (m : ℕ) (G : Edges m) (l : X ↪ Fin m),
      m ≤ modelSize X P ∧ network Q G l ∧ ∀ v, outdegree G v ≠ 1 := by
  obtain ⟨r, hr, head⟩ := appropriate_root E label h.2.1
  choose u v hu hv he using fun p => witnesses h.1 h.2.1 (label (Q.first p)) (label (Q.second p))
  let s := insert r (univ.image label ∪ (univ.image u ∪ univ.image v))
  have hsub (a : X) : label a ∈ s :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ a)))
  have hgood : ∀ a ∈ s, adequate E label a := by
    intro a ha
    rcases mem_insert.mp ha with h | ha
    · exact h.symm ▸ hr
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨x, _, hx⟩ := mem_image.mp ha
      exact .inl ⟨x, hx⟩
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨p, _, rfl⟩ := mem_image.mp ha
      exact adequate_minimal (hu p)
    obtain ⟨p, _, rfl⟩ := mem_image.mp ha
    exact adequate_minimal (hv p)
  choose f hf using fun a => represented (hsub a)
  let small : X ↪ Fin s.card :=
    ⟨f, fun a b e => label.injective ((hf a).symm.trans ((congrArg (index s) e).trans (hf b)))⟩
  have hs (a : X) : index s (small a) = label a := hf a
  obtain ⟨hleaf, phy⟩ := is_phylo small hs hgood h.2.2.1
  refine ⟨s.card, graph E s, small, ?_, ⟨topological h.1 s, ?_, hleaf, ?_⟩, phy⟩
  · have hb : s.card ≤ (univ.image label).card + ((univ.image u).card + (univ.image v).card) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _)
    have c {α : Type} [Fintype α] (w : α → Fin n) : (univ.image w).card ≤ Fintype.card α :=
      card_image_le.trans_eq card_univ
    unfold modelSize
    have := c label
    have := c u
    have := c v
    omega
  · obtain ⟨i, hi⟩ := represented (show r ∈ s from mem_insert_self _ _)
    exact ⟨i, fun j => path.mpr (hi.symm ▸ head _ (hgood _ (selected s j)))⟩
  · have su (p : P) : u p ∈ s :=
      mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ p))))
    have sv (p : P) : v p ∈ s :=
      mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ p))))
    apply preserve Q label small h.2.2.2
    · intro p t
      rw [← hs (Q.first p), ← hs (Q.second p)]
      exact at_lca (by rw [hs, hs]; exact hu p) (by rw [hs, hs]; exact hv p)
        (by rw [hs, hs]; exact he p) (su p) (sv p)
    · intro p t ht
      have ht' := (hu p).2.2 _ ht.1 ht.2.1 (ht.2.2 _ (hu p).1 (hu p).2.1)
      exact ht'.symm ▸ su p

theorem compact_network {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) :
    ∃ (m : ℕ) (G : Edges m) (l : X ↪ Fin m),
      m ≤ modelSize X P ∧ network Q G l ∧ phylo G := by
  obtain ⟨m, G, l, hm, hG, hdeg⟩ := small_network Q E label h
  exact ⟨m, G, l, hm, hG, fun v h => (hdeg v h).elim⟩

end OrdinalLCA
