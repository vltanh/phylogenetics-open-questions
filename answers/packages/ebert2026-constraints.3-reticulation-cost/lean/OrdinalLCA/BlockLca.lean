module

public import OrdinalLCA.Ranking

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

variable {m : ℕ} (e : V G ≃ Fin m)

def old (x : Fin n) := e (.inl x)

lemma inj : Function.Injective (old e) :=
  fun _ _ h => Sum.inl.inj (e.injective h)

lemma inherits (hs : sound G) :
    Below (translate e) (old e x) (old e y) ↔ Below G.E x y := old_order e hs

lemma hub_visible (hs : sound G) (p : Hub G) :
    Below (translate e) (old e x) (e (.inr p)) ↔ ∀ b ∈ p.val.2.1, lt G x b :=
  (travel e).trans ⟨fun h => to_old hs h, via (G := G) (.inr p) x⟩

lemma no_new_lca (hs : sound G) (p : Hub G) :
    ¬ LCA (translate e) (old e x) (old e y) (e (.inr p)) := by
  intro hl
  let t : Hub G := ⟨(p.val.1, p.val.2.1, !p.val.2.2), p.property⟩
  have ht := hl.2.2 (e (.inr t))
    ((hub_visible e hs t).mpr ((hub_visible e hs p).mp hl.1))
    ((hub_visible e hs t).mpr ((hub_visible e hs p).mp hl.2.1))
  rcases tier_separated e ht hs with he | he
  · have hh := congrArg (fun v : Hub G => v.val.2.2) (Sum.inr.inj he)
    change (!p.val.2.2) = p.val.2.2 at hh
    cases h : p.val.2.2 <;> simp [h] at hh
  · exact (lt_irrefl (tier G (.inr p))) he

lemma old_lca (hs : sound G) {z : Fin n} :
    LCA (translate e) (old e x) (old e y) (old e z) ↔ LCA G.E x y z := by
  constructor
  · intro hl
    exact ⟨(inherits e hs).mp hl.1, (inherits e hs).mp hl.2.1, fun v hx hy =>
      (inherits e hs).mp (hl.2.2 (old e v) ((inherits e hs).mpr hx) ((inherits e hs).mpr hy))⟩
  intro hl
  refine ⟨(inherits e hs).mpr hl.1, (inherits e hs).mpr hl.2.1, ?_⟩
  intro v hx hy
  obtain ⟨a, rfl⟩ := e.surjective v
  cases a with
  | inl a =>
    exact (inherits e hs).mpr
      (hl.2.2 a ((inherits e hs).mp hx) ((inherits e hs).mp hy))
  | inr p =>
    have hlow (a) (ha : a ∈ p.val.2.1) : Below G.E z a :=
      hl.2.2 a (((hub_visible e hs p).mp hx) _ ha).1 (((hub_visible e hs p).mp hy) _ ha).1
    refine (hub_visible e hs p).mpr fun a ha => ⟨hlow _ ha, fun he => ?_⟩
    exact p.property.2.1 ⟨a, ha, he ▸ hlow⟩

lemma all_lca (hs : sound G) (x y : Fin n) (v : Fin m)
    (h : LCA (translate e) (old e x) (old e y) v) :
    ∃ z, old e z = v ∧ LCA G.E x y z := by
  obtain ⟨a, rfl⟩ := e.surjective v
  cases a with
  | inl a => exact ⟨a, rfl, (old_lca e hs).mp h⟩
  | inr p => exact False.elim (no_new_lca e hs p h)

def relabel {X : Type} (label : X ↪ Fin n) : X ↪ Fin m :=
  ⟨old e ∘ label, (inj e).comp label.injective⟩

lemma conform {X P : Type} (hs : sound G) (Q : Problem X P) (label : X ↪ Fin n)
    (hc : conforms Q G.E label) :
    conforms Q (translate e) (relabel e label) := by
  constructor
  · intro p q h
    obtain ⟨u, v, hu, hv, he⟩ := hc.1 p q h
    refine ⟨old e u, old e v, (old_lca e hs).mpr hu, (old_lca e hs).mpr hv, ?_⟩
    simpa only [inherits e hs, (inj e).eq_iff, ne_eq] using he
  · intro p q h
    obtain ⟨h1, h2⟩ := hc.2 p q h
    constructor
    · intro hm
      obtain ⟨u, v, hu, hv⟩ := h1 hm
      exact ⟨old e u, old e v, (old_lca e hs).mpr hu, (old_lca e hs).mpr hv⟩
    intro i j hi hj hij
    obtain ⟨a, rfl, ha⟩ := all_lca e hs _ _ _ hi
    obtain ⟨b, rfl, hb⟩ := all_lca e hs _ _ _ hj
    obtain ⟨he, hn⟩ := h2 _ _ ha hb ((inherits e hs).mp hij)
    exact ⟨congrArg _ he, hn⟩

end Routing
end OrdinalLCA
