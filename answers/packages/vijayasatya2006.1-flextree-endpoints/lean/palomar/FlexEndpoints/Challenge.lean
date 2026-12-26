module

public import FlexEndpoints.Model

set_option autoImplicit false

public section

namespace FlexEndpoints

open scoped BigOperators

variable {n : ℕ} (T : ParentTree n) (g : Genotype n)

theorem parity_indicator (d e t : ℕ) (he : e ≤ 1) (_ht : t ≤ 1)
    (h : d = e + 2 * t) :
    e = 1 ↔ d % 2 = 1 := by
  sorry

theorem local_dependence (T' : ParentTree n) (v : Fin (n + 1))
    (hp : ∀ i, T.parent i = v ↔ T'.parent i = v) :
    degree T g v = degree T' g v ∧
      (v ∈ endVertices T g ↔ v ∈ endVertices T' g) := by
  sorry

theorem deferred_parent_domain {V : Type*} [DecidableEq V]
    (p0 alt p : V) (alternates : Finset V)
    (ha : alt ∈ alternates) (hp : p = p0 ∨ p = alt) :
    p ∈ insert p0 alternates := by
  sorry

theorem separate_component_minima {A B : Type*} (f : A → ℕ) (g : B → ℕ)
    (a : A) (b : B) (ha : ∀ x, f a ≤ f x) (hb : ∀ y, g b ≤ g y) :
    ∀ pair : A × B, f a + g b ≤ f pair.1 + g pair.2 := by
  sorry

theorem last_active_forced (h : FeasibleRow T g) :
    lastActive g ∈ endVertices T g := by
  sorry

theorem degree_sum : (∑ v, degree T g v) = 2 * g.hetero.card := by
  sorry

theorem heterozygous_endpoint_count (h : FeasibleRow T g) (hn : g.hetero.Nonempty) :
    (endVertices T g).card = 2 := by
  sorry

theorem homozygous_endpoints (u v : Fin (n + 1)) (hh : g.hetero = ∅)
    (h : Explains T g u v) : endVertices T g = {u,v} := by
  sorry

theorem occupied_count_of_endpoint_sets {R : Type*} [Fintype R] (rows : R → Genotype n)
    (u v : R → Fin (n + 1)) (h : ∀ r, endVertices T (rows r) = {u r,v r}) :
    (occupied T rows).card = ((Finset.univ.image u) ∪ (Finset.univ.image v)).card := by
  sorry

end FlexEndpoints
