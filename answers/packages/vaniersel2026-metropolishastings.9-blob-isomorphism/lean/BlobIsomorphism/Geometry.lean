module

public import BlobIsomorphism.ShapeDefs
public import BlobIsomorphism.Orbit

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V : Type} {G : Network V} {a u v x y : V} {S : Set V} {i : Set Key}

lemma bridge_place_mem [Finite V] (hg : Proper G a) (h : Bridge G a S x y) (u : V) :
    key G S ∈ place G a u ↔ u ∈ S := by
  constructor
  · rintro ⟨T, z, w, ht, hk, hu⟩
    obtain ⟨rfl, _, _⟩ := bridge_key_unique hg h ht hk.symm
    exact hu
  · exact fun hu => ⟨_, _, _, h, rfl, hu⟩

lemma different_place [Finite V] (hg : Proper G a)
    (h : Bridge G a S x y) (hu : u ∈ S) (hv : v ∉ S) : place G a u ≠ place G a v := by
  intro he
  exact hv ((bridge_place_mem hg h v).mp (he ▸ (bridge_place_mem hg h u).mpr hu))

lemma exterior_diff [Finite V] (hg : Proper G a) (h : exterior G a u S)
    (hv : v ∈ S) : place G a u ≠ place G a v := by
  obtain ⟨w, h | h⟩ := h
  · exact (different_place hg h hv h.outside).symm
  · exact different_place hg h h.inside (fun hh => hh hv)

lemma exterior_cross (h : exterior G a u S) (hx : x ∈ S) (hy : y ∉ S)
    (he : Adj G x y) : y = u := by
  obtain ⟨w, h | h⟩ := h
  · exact (h.unique _ hx _ hy he).2
  · exact (h.unique _ hy _ (fun hh => hh hx) (adj_swap he)).1

lemma external_edge (hu : place G a u ≠ place G a v) (he : Adj G u v) :
    ∃ S, exterior G a u S ∧ v ∈ S := by
  have hn : ¬(place G a u ⊆ place G a v ∧ place G a v ⊆ place G a u) :=
    fun h => hu (Set.Subset.antisymm h.1 h.2)
  rcases not_and_or.mp hn with h | h
  · obtain ⟨j, ⟨S, x, y, hs, hk, hx⟩, hh⟩ := Set.not_subset.mp h
    have hv : v ∉ S := fun hm => hh ⟨_, _, _, hs, hk, hm⟩
    obtain ⟨rfl, rfl⟩ := hs.unique _ hx _ hv he
    exact ⟨Sᶜ, ⟨v, Or.inr (by rw [compl_compl]; exact hs)⟩, hv⟩
  · obtain ⟨j, ⟨S, x, y, hs, hk, hx⟩, hh⟩ := Set.not_subset.mp h
    have hv : u ∉ S := fun hm => hh ⟨_, _, _, hs, hk, hm⟩
    obtain ⟨rfl, rfl⟩ := hs.unique _ hx _ hv (adj_swap he)
    exact ⟨S, ⟨v, Or.inl hs⟩, hx⟩

lemma external_pinned (hu : place G a u ≠ place G a v) (he : Adj G u v) :
    (pins G a u).Nonempty := by
  obtain ⟨S, ⟨w, h | h⟩, _⟩ := external_edge hu he
  · exact ⟨(key G S, false), _, _, _, h, rfl, rfl⟩
  · exact ⟨(key G Sᶜ, true), _, _, _, h, rfl, rfl⟩

lemma pinned_exterior [Finite V] (hg : Proper G a) (h : (pins G a u).Nonempty) :
    ∃ v, Adj G u v ∧ place G a u ≠ place G a v := by
  obtain ⟨⟨k, b⟩, S, x, y, hs, _, hv⟩ := h
  have he := different_place hg hs hs.inside hs.outside
  cases b
  · rw [show u = y from hv]
    exact ⟨x, Or.inl (by rw [hs.backward]; decide), he.symm⟩
  · rw [show u = x from hv]
    exact ⟨y, Or.inl (by rw [hs.forward]; decide), he⟩

lemma enlarged_mem [Finite V] (hg : Proper G a) (X : Set (Part G a i)) (v : Part G a i) :
    v.val ∈ enlarge G a X ↔ v ∈ X := by
  constructor
  · rintro ⟨u, hu, he | ⟨S, hs, hv⟩⟩
    · exact (Subtype.ext he : v = u) ▸ hu
    · exact (exterior_diff hg hs hv (u.property.trans v.property.symm)).elim
  · exact fun hv => ⟨v, hv, Or.inl rfl⟩

lemma enlarged_cross {X : Set (Part G a i)}
    (hu : u ∈ enlarge G a X) (hv : v ∉ enlarge G a X) (he : Adj G u v) :
    ∃ x ∈ X, ∃ y ∉ X, u = x.val ∧ v = y.val := by
  obtain ⟨x, hx, h | ⟨S, hs, hu'⟩⟩ := hu
  · have hp : place G a u = place G a v := by
      by_contra hn
      obtain ⟨S, hs, hv'⟩ := external_edge hn he
      exact hv ⟨x, hx, Or.inr ⟨S, h ▸ hs, hv'⟩⟩
    let y : Part G a i := ⟨v, hp.symm.trans (h.symm ▸ x.property)⟩
    exact ⟨x, hx, y, fun hy => hv ⟨y, hy, Or.inl rfl⟩, h, rfl⟩
  · have hv' : v ∉ S := fun hm => hv ⟨x, hx, Or.inr ⟨S, hs, hm⟩⟩
    exact (hv ⟨x, hx, Or.inl (exterior_cross hs hu' hv' he)⟩).elim

/-- Every position of the comparison is connected. -/
theorem blob_connected {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Proper G a) (i : Set Key) : Connected (blob G a i) := by
  rintro X ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨u, hu, v, hv, e⟩ := hg.connected (enlarge G a X)
    ⟨x.val, (enlarged_mem hg X x).mpr hx⟩ ⟨y.val, fun h => hy ((enlarged_mem hg X y).mp h)⟩
  obtain ⟨s, hs, t, ht, rfl, rfl⟩ := enlarged_cross hu hv e
  exact ⟨s, hs, t, ht, e⟩

lemma blob_mark (hg : Proper G a) (w : Part G a i) :
    ∃ u, marked ((blob G a i).label u) := by
  by_cases h : place G a a = i
  · exact ⟨⟨a, h⟩, Or.inl (show G.label a ≠ none by rw [hg.anchor]; simp)⟩
  obtain ⟨x, hx, y, hy, he⟩ := hg.connected {v | place G a v = i}
    ⟨w.val, w.property⟩ ⟨a, h⟩
  exact ⟨⟨x, hx⟩, Or.inr (external_pinned (fun hh => hy (hh.symm.trans hx)) he)⟩

end BlobIsomorphismProof
