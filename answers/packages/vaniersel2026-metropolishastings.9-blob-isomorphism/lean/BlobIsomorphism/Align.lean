module

public import BlobIsomorphism.Cuts

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V W C : Type} {G : Table V C} {H : Table W C}

def invIso (e : Iso G H) : Iso H G :=
  ⟨e.val.symm, fun y => by rw [e.property.1, e.val.apply_symm_apply],
    fun x y => by rw [e.property.2, e.val.apply_symm_apply, e.val.apply_symm_apply]⟩

lemma map_adj (e : Iso G H) {x y : V} (h : Adj G x y) : Adj H (e.val x) (e.val y) := by
  rwa [Adj, ← e.property.2, ← e.property.2]

variable {N : Network V} {M : Network W} {a : V} {b : W}

lemma map_anchor (e : Iso N M) (hg : Proper N a) (hh : Proper M b) : e.val a = b :=
  hh.unique _ _ 0 ((e.property.1 a).symm.trans hg.anchor) hh.anchor

lemma map_bridge (e : Iso N M) (hg : Proper N a) (hh : Proper M b)
    {S : Set V} {x y : V} (h : Bridge N a S x y) :
    Bridge M b (e.val '' S) (e.val x) (e.val y) := by
  have mem : ∀ x : V, e.val x ∈ e.val '' S ↔ x ∈ S :=
    fun _ => e.val.injective.mem_set_image
  refine ⟨⟨(mem x).2 h.inside, fun h' => h.outside ((mem y).1 h'), ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ v hv h'
    obtain ⟨v, rfl⟩ := e.val.surjective v
    have ev : Adj N u v := by
      rwa [Adj, e.property.2, e.property.2]
    obtain ⟨rfl, rfl⟩ := h.unique u hu v (fun ht => hv ((mem v).2 ht)) ev
    exact ⟨rfl, rfl⟩
  · rw [← map_anchor e hg hh, mem]
    exact h.away
  · exact (e.property.2 x y).symm.trans h.forward
  · exact (e.property.2 y x).symm.trans h.backward

lemma map_key (e : Iso N M) (S : Set V) : key M (e.val '' S) = key N S := by
  unfold key
  rw [Set.ncard_image_of_injective _ e.val.injective]
  congr 1
  ext i
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, (e.property.1 x).trans h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨e.val x, ⟨x, hx, rfl⟩, (e.property.1 x).symm.trans h⟩

private lemma map_place_sub (e : Iso N M) (hg : Proper N a) (hh : Proper M b)
    (u : V) : place N a u ⊆ place M b (e.val u) := by
  rintro k ⟨S, x, y, hs, h, hu⟩
  exact ⟨_, _, _, map_bridge e hg hh hs, (map_key e S).trans h, ⟨u, hu, rfl⟩⟩

private lemma map_pins_sub (e : Iso N M) (hg : Proper N a) (hh : Proper M b)
    (u : V) : pins N a u ⊆ pins M b (e.val u) := by
  rintro k ⟨S, x, y, hs, h, hu⟩
  refine ⟨_, _, _, map_bridge e hg hh hs, (map_key e S).trans h, ?_⟩
  rw [hu, apply_ite e.val]

/-- Isomorphisms of the original labelled graphs preserve blob positions and ports. -/
theorem alignment {V W : Type} {N : Network V} {M : Network W} {a : V} {b : W}
    (e : Iso N M) (hg : Proper N a) (hh : Proper M b) (u : V) :
    place N a u = place M b (e.val u) ∧ pins N a u = pins M b (e.val u) := by
  constructor
  · apply Set.Subset.antisymm (map_place_sub e hg hh u)
    simpa [invIso] using map_place_sub (invIso e) hh hg (e.val u)
  · apply Set.Subset.antisymm (map_pins_sub e hg hh u)
    simpa [invIso] using map_pins_sub (invIso e) hh hg (e.val u)

end BlobIsomorphismProof
