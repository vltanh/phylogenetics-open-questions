import GorensteinGluing.Defs

namespace GorensteinGluing.Bigrading

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- Matching canonical bidegrees give a principal translate, constructively. -/
theorem matched_shift_principal (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (h0 : d.zero u = e.zero v) (h1 : d.one u = e.one v) :
    d.GeneratedByOne e u v := by
  refine ⟨(u, v), ?_, ?_⟩
  · refine ⟨0, 0, ?_, h0, h1⟩
    simp
  · intro p hp
    rcases hp with ⟨x, y, rfl, hc⟩
    refine ⟨(x, y), ?_, rfl⟩
    rcases hc with ⟨hc0, hc1⟩
    simp only [map_add] at hc0 hc1
    constructor <;> dsimp <;> omega

/-- The mismatch (3,3) versus (2,4) forces codegree at least seven. -/
theorem mismatch_lower (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    {p : M × N} (hp : d.ShiftedFiber e u v p) :
    7 ≤ d.total p.1 := by
  rcases hp with ⟨x, y, rfl, hc⟩
  rcases hc with ⟨h0, h1⟩
  simp only [map_add, hu0, hu1, hv0, hv1] at h0 h1
  simp only [total, map_add, hu0, hu1]
  omega

/-- Equality in the codegree bound determines both residual bidegrees exactly. -/
theorem mismatch_minimum_iff (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x : M) (y : N) (hc : d.Compatible e (u + x, v + y)) :
    d.total (u + x) = 7 ↔
      d.zero x = 0 ∧ d.one x = 1 ∧ e.zero y = 1 ∧ e.one y = 0 := by
  rcases hc with ⟨h0, h1⟩
  simp only [map_add, hu0, hu1, hv0, hv1] at h0 h1
  simp only [total, map_add, hu0, hu1]
  omega

/-- Any (0,1)/(1,0) residual pair gives a compatible minimum point. -/
theorem mismatch_minimum_point (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x : M) (y : N) (hx0 : d.zero x = 0) (hx1 : d.one x = 1)
    (hy0 : e.zero y = 1) (hy1 : e.one y = 0) :
    d.ShiftedFiber e u v (u + x, v + y) ∧ d.total (u + x) = 7 := by
  constructor
  · refine ⟨x, y, rfl, ?_⟩
    constructor <;> simp [hu0, hu1, hv0, hv1, hx0, hx1, hy0, hy1]
  · simp [total, hu0, hu1, hx0, hx1]

/-- On a positive compatible fiber, two distinct lowest-degree points rule out
one additive generator. No Gorenstein property is defined or assumed. -/
theorem two_minima_not_principal (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (k : ℕ)
    (hlower : ∀ z : M × N, d.ShiftedFiber e u v z → k ≤ d.total z.1)
    (p q : M × N) (hp : d.ShiftedFiber e u v p)
    (hq : d.ShiftedFiber e u v q) (hpdeg : d.total p.1 = k)
    (hqdeg : d.total q.1 = k) (hne : p ≠ q) :
    ¬d.GeneratedByOne e u v := by
  rintro ⟨z, hz, hgen⟩
  have hzdeg := hlower z hz
  have eqz : ∀ w : M × N, d.ShiftedFiber e u v w → d.total w.1 = k → w = z := by
    intro w hw hwdeg
    rcases hgen w hw with ⟨r, hr, hwr⟩
    have hsum : d.total w.1 = d.total z.1 + d.total r.1 := by
      rw [hwr]
      simp [total, map_add]
      omega
    have hrdeg : d.zero r.1 + d.one r.1 = 0 := by
      change d.total r.1 = 0
      omega
    have hrzero : r.1 = 0 := d.positive r.1 hrdeg
    have hrtotal : e.zero r.2 + e.one r.2 = 0 := by
      rcases hr with ⟨h0, h1⟩
      rw [← h0, ← h1]
      exact hrdeg
    have hrszero : r.2 = 0 := e.positive r.2 hrtotal
    have hrall : r = 0 := Prod.ext hrzero hrszero
    simpa [hrall] using hwr
  exact hne ((eqz p hp hpdeg).trans (eqz q hq hqdeg).symm)

/-- Explicit non-principality for the first mismatched gluing. -/
theorem mismatch_not_principal [IsLeftCancelAdd M]
    (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x₀ x₁ : M) (y : N)
    (hx₀0 : d.zero x₀ = 0) (hx₀1 : d.one x₀ = 1)
    (hx₁0 : d.zero x₁ = 0) (hx₁1 : d.one x₁ = 1)
    (hy0 : e.zero y = 1) (hy1 : e.one y = 0) (hne : x₀ ≠ x₁) :
    ¬d.GeneratedByOne e u v := by
  have h₀ := mismatch_minimum_point d e u v hu0 hu1 hv0 hv1 x₀ y hx₀0 hx₀1 hy0 hy1
  have h₁ := mismatch_minimum_point d e u v hu0 hu1 hv0 hv1 x₁ y hx₁0 hx₁1 hy0 hy1
  apply two_minima_not_principal d e u v 7
    (fun z hz => mismatch_lower d e u v hu0 hu1 hv0 hv1 hz)
    (u + x₀, v + y) (u + x₁, v + y) h₀.1 h₁.1 h₀.2 h₁.2
  intro h
  exact hne (add_left_cancel (congrArg Prod.fst h))

end GorensteinGluing.Bigrading
