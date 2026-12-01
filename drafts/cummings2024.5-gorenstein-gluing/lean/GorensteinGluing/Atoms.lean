import GorensteinGluing.Defs

namespace GorensteinGluing

variable {P M : Type*} [AddCommMonoid M]

/-- A sum of unit-degree rays has degree equal to its list length. -/
theorem degree_ray_sum (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (ps : List P) :
    d (ps.map ray).sum = ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [hray, ih, Nat.add_comm]

/-- There are no nonzero generated semigroup elements of degree zero. -/
theorem generated_degree_zero (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) {x : M}
    (hx : Generated ray x) (hd : d x = 0) : x = 0 := by
  rcases hx with ⟨ps, rfl⟩
  have hlen : ps.length = 0 := by
    simpa [degree_ray_sum d ray hray ps] using hd
  cases ps with
  | nil => simp
  | cons p ps => simp at hlen

/-- Degree-one generated elements are exactly the original rays. -/
theorem generated_degree_one (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) {x : M}
    (hx : Generated ray x) (hd : d x = 1) : ∃ p, x = ray p := by
  rcases hx with ⟨ps, rfl⟩
  have hlen : ps.length = 1 := by
    simpa [degree_ray_sum d ray hray ps] using hd
  cases ps with
  | nil => simp at hlen
  | cons p ps =>
      cases ps with
      | nil => exact ⟨p, by simp⟩
      | cons q qs => simp at hlen

/-- At the published codegree six, an interior lattice point is the canonical
point itself. This proves that a mismatched edge prevents degree-six gluing. -/
theorem canonical_at_six (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (base : M) (hbase : d base = 6)
    {x : M} (hx : CanonicalTranslate ray base x) (hd : d x = 6) :
    x = base := by
  rcases hx with ⟨r, hr, rfl⟩
  have hz : d r = 0 := by
    rw [map_add, hbase] at hd
    omega
  rw [generated_degree_zero d ray hray hr hz, add_zero]

/-- At total degree seven, every interior lattice point is the canonical point
plus exactly one published ray. -/
theorem canonical_at_seven (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (base : M) (hbase : d base = 6)
    {x : M} (hx : CanonicalTranslate ray base x) (hd : d x = 7) :
    ∃ p, x = base + ray p := by
  rcases hx with ⟨r, hr, rfl⟩
  have ho : d r = 1 := by
    rw [map_add, hbase] at hd
    omega
  rcases generated_degree_one d ray hray hr ho with ⟨p, rfl⟩
  exact ⟨p, rfl⟩

/-- Distinct source rays remain distinct after translation. -/
theorem translated_ray_injective [IsLeftCancelAdd M] (ray : P → M)
    (hinj : Function.Injective ray) (base : M) :
    Function.Injective (fun p => base + ray p) := by
  intro p q h
  exact hinj (add_left_cancel h)

/-- The complete port rule, including both directions of every edge. -/
theorem port_rule_iff (s t a b : Bool) :
    PortCompatible s t a b ↔ PortRule s t a b := by
  cases s <;> cases t <;> cases a <;> cases b <;>
    simp [PortCompatible, PortRule, canonicalOne]

/-- Degree-six canonical shifts match exactly at ports of the same kind. -/
theorem canonical_port_match_iff (s t : Bool) :
    canonicalOne s = canonicalOne t ↔ s = t := by
  cases s <;> cases t <;> decide

/-- Mismatched canonical ports cannot be glued at total degree six. -/
theorem mismatched_port_obstruction (s t : Bool) (h : s ≠ t) :
    canonicalOne s ≠ canonicalOne t := by
  intro he
  exact h ((canonical_port_match_iff s t).mp he)

end GorensteinGluing
