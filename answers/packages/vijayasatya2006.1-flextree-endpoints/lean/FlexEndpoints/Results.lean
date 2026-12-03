import FlexEndpoints.Model

namespace FlexEndpoints
open scoped BigOperators

variable {n : ℕ} (T : ParentTree n) (g : Genotype n)

theorem capacity_conditions_iff :
    FeasibleRow T g ↔ ∃ u v, Explains T g u v := by
  sorry

theorem endpoints_exact (u v : Fin (n + 1)) (h : Explains T g u v) :
    endVertices T g = {u, v} := by
  sorry

theorem last_active_forced (h : FeasibleRow T g) :
    lastActive g ∈ endVertices T g := by
  sorry

theorem parity_indicator (d e t : ℕ) (he : e ≤ 1) (ht : t ≤ 1)
    (h : d = e + 2 * t) :
    e = 1 ↔ d % 2 = 1 := by
  sorry

theorem local_dependence (T' : ParentTree n) (v : Fin (n + 1))
    (hp : ∀ i, T.parent i = v ↔ T'.parent i = v) :
    degree T g v = degree T' g v ∧
      (v ∈ endVertices T g ↔ v ∈ endVertices T' g) := by
  sorry

theorem occupied_count {R : Type*} [Fintype R] (rows : R → Genotype n)
    (u v : R → Fin (n + 1)) (h : ∀ r, Explains T (rows r) (u r) (v r)) :
    (occupied T rows).card =
      ((Finset.univ.image u) ∪ (Finset.univ.image v)).card := by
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

end FlexEndpoints
