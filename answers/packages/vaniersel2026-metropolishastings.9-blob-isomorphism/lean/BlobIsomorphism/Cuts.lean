module

public import BlobIsomorphism.Defs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W C : Type} {G : Table V C} {x y : V} {S T : Set V}

lemma adj_swap (h : Adj G x y) : Adj G y x := Or.symm h

lemma swap_side (h : Side G S x y) : Side G Sᶜ y x := by
  refine ⟨h.outside, fun hh => hh h.inside, ?_⟩
  intro u hu v hv huv
  exact And.symm (h.unique v (not_not.mp hv) u hu (adj_swap huv))

private lemma cross_inside (hg : Connected G) (h : Side G S x y) {p q : V}
    (hp : p ∈ S) (ht : p ∈ T) (hq : q ∈ S) (hn : q ∉ T) :
    ∃ u ∈ S, ∃ v ∈ S, u ∈ T ∧ v ∉ T ∧ Adj G u v := by
  by_cases hx : x ∈ T
  · obtain ⟨v, hv, u, hu, e⟩ := hg (S \ T) ⟨q, hq, hn⟩ ⟨x, fun h' => h'.2 hx⟩
    have us : u ∈ S := by
      by_contra hh
      exact hv.2 ((h.unique v hv.1 u hh e).1.symm ▸ hx)
    exact ⟨u, us, v, hv.1, by_contra fun hh => hu ⟨us, hh⟩, hv.2, adj_swap e⟩
  · obtain ⟨u, hu, v, hv, e⟩ := hg (S ∩ T) ⟨p, hp, ht⟩ ⟨x, fun h' => hx h'.2⟩
    have vs : v ∈ S := by
      by_contra hh
      exact hx ((h.unique u hu.1 v hh e).1 ▸ hu.2)
    exact ⟨u, hu.1, v, vs, hu.2, fun hh => hv ⟨vs, hh⟩, e⟩

/-- Two overlapping sides away from the anchor are nested. -/
theorem nested_bridges {V : Type} {G : Network V} {a x y z w : V} {S T : Set V}
    (hg : Connected G) (s : Bridge G a S x y) (t : Bridge G a T z w)
    (hst : (S ∩ T).Nonempty) :
    S ⊆ T ∨ T ⊆ S := by
  by_contra! h
  obtain ⟨p, hp, ht⟩ := hst
  obtain ⟨q, hq, hn⟩ := Set.not_subset.mp h.1
  obtain ⟨r, hr, hm⟩ := Set.not_subset.mp h.2
  obtain ⟨u, hu, v, _, hut, hvt, e⟩ := cross_inside hg s.toSide hp ht hq hn
  obtain ⟨u', hu', v', _, hut', hvt', e'⟩ :=
    cross_inside hg (swap_side s.toSide) hm hr s.away t.away
  have eu := (t.unique u hut v hvt e).1
  have eu' := (t.unique u' hut' v' hvt' e').1
  exact hu' (eu.trans eu'.symm ▸ hu)

/-- Side cardinality distinguishes cuts along chains with repeated taxa. -/
theorem bridge_key_unique {V : Type} [Finite V] {G : Network V} {a x y z w : V}
    {S T : Set V} (hg : Proper G a) (s : Bridge G a S x y) (t : Bridge G a T z w)
    (hk : key G S = key G T) :
    S = T ∧ x = z ∧ y = w := by
  obtain ⟨hc, hl⟩ := Prod.mk.inj hk
  have inter : (S ∩ T).Nonempty := by
    by_cases h : taxa G S = ∅
    · obtain ⟨p, hp⟩ := hg.pole
      exact ⟨p, hp S x y s h, hp T z w t (hl.symm.trans h)⟩
    · obtain ⟨i, hi⟩ := Set.ne_empty_iff_nonempty.mp h
      obtain ⟨u, hu, hu'⟩ := hi
      have : i ∈ taxa G T := hl ▸ (show i ∈ taxa G S from ⟨u, hu, hu'⟩)
      obtain ⟨v, hv, hv'⟩ := this
      exact ⟨u, hu, hg.unique v u i hv' hu' ▸ hv⟩
  have he : S = T := by
    rcases nested_bridges hg.connected s t inter with h | h
    · exact Set.eq_of_subset_of_ncard_le h hc.ge
    · exact (Set.eq_of_subset_of_ncard_le h hc.le).symm
  subst T
  exact ⟨rfl, t.unique x s.inside y s.outside (Or.inl (by rw [s.forward]; decide))⟩

section Boundary

variable {N : Network V} {a u v : V} {k : Key}

lemma opposite_pins [Finite V] (hg : Proper N a)
    (hu : (k, true) ∈ pins N a u) (hv : (k, false) ∈ pins N a v) :
    N.edge u v = (1, 0) ∧ N.edge v u = (1, 0) := by
  obtain ⟨S, x, y, hs, h, hx⟩ := hu
  obtain ⟨T, z, w, ht, h', hw⟩ := hv
  obtain ⟨rfl, rfl, rfl⟩ := bridge_key_unique hg hs ht (h.trans h'.symm)
  rw [show u = x from hx, show v = y from hw]
  exact ⟨hs.forward, hs.backward⟩

lemma same_pin [Finite V] (hg : Proper N a) {p : Key × Bool}
    (hu : p ∈ pins N a u) (hv : p ∈ pins N a v) : u = v := by
  obtain ⟨S, x, y, hs, h, hx⟩ := hu
  obtain ⟨T, z, w, ht, h', hw⟩ := hv
  obtain ⟨rfl, rfl, rfl⟩ := bridge_key_unique hg hs ht (h.trans h'.symm)
  exact hx.trans hw.symm

private lemma separates (hu : k ∈ place N a u) (hv : k ∉ place N a v) (e : Adj N u v) :
    (k, true) ∈ pins N a u ∧ (k, false) ∈ pins N a v := by
  obtain ⟨S, x, y, hs, h, hx⟩ := hu
  have hv' : v ∉ S := fun hh => hv ⟨S, x, y, hs, h, hh⟩
  obtain ⟨rfl, rfl⟩ := hs.unique u hx v hv' e
  exact ⟨⟨S, u, v, hs, h, rfl⟩, ⟨S, u, v, hs, h, rfl⟩⟩

lemma cross_transfer [Finite V] [Finite W] {M : Network W} {b u' v' : W}
    (hg : Proper N a) (hh : Proper M b)
    (hne : place N a u ≠ place N a v)
    (hu : pins N a u = pins M b u') (hv : pins N a v = pins M b v')
    (e : Adj N u v) : N.edge u v = M.edge u' v' := by
  have h : ¬(place N a u ⊆ place N a v ∧ place N a v ⊆ place N a u) :=
    fun h => hne (Set.Subset.antisymm h.1 h.2)
  rcases not_and_or.mp h with h | h
  · obtain ⟨j, hp, hq⟩ := Set.not_subset.mp h
    obtain ⟨hs, ht⟩ := separates hp hq e
    exact (opposite_pins hg hs ht).1.trans (opposite_pins hh (hu ▸ hs) (hv ▸ ht)).1.symm
  · obtain ⟨j, hp, hq⟩ := Set.not_subset.mp h
    obtain ⟨hs, ht⟩ := separates hp hq (adj_swap e)
    exact (opposite_pins hg hs ht).2.trans (opposite_pins hh (hv ▸ hs) (hu ▸ ht)).2.symm

lemma cross_agree [Finite V] [Finite W] {M : Network W} {b u' v' : W}
    (hg : Proper N a) (hh : Proper M b)
    (hne : place N a u ≠ place N a v) (hne' : place M b u' ≠ place M b v')
    (hu : pins N a u = pins M b u') (hv : pins N a v = pins M b v') :
    N.edge u v = M.edge u' v' := by
  by_cases h : N.edge u v = (0, 0)
  · by_cases h' : M.edge u' v' = (0, 0)
    · exact h.trans h'.symm
    · exact (cross_transfer hh hg hne' hu.symm hv.symm (Or.inl h')).symm
  · exact cross_transfer hg hh hne hu hv (Or.inl h)

end Boundary

end BlobIsomorphismProof
