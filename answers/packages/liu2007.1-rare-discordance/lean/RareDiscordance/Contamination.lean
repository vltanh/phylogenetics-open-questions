module

public import RareDiscordance.LawDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma vector_support {p : X → K} (hp : ProbabilityVector p) : ∃ x, 0 < p x := by
  by_contra! he
  have h := Finset.sum_nonpos (s := Finset.univ) fun x _ => he x
  rw [hp.2] at h
  exact not_le.mpr zero_lt_one h

lemma vector_mass {p : X → K} (hp : ProbabilityVector p) (A : Finset X) :
    0 ≤ mass p A ∧ mass p A ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => hp.1 x, ?_⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
    (fun x _ _ => hp.1 x)) hp.2.le

/-- `prop:mechanism` A convex mixture is a law. -/
theorem blend_law (e : K) (p h : X → K) (he : 0 ≤ e ∧ e ≤ 1)
    (hp : ProbabilityVector p) (hh : ProbabilityVector h) :
    ProbabilityVector (blend e p h) := by
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr he.2) (hp.1 x))
    (mul_nonneg he.1 (hh.1 x)), ?_⟩
  simp only [blend, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hh.2, mul_one,
    sub_add_cancel]

/-- `prop:minimum` Compatibility is coordinatewise dominance. -/
theorem dominance (p r : X → K) (e : K) (hp : ProbabilityVector p)
    (hr : ProbabilityVector r) (he : 0 ≤ e) :
    Compatible e p r ↔ ∀ x, (1 - e) * p x ≤ r x := by
  constructor
  · rintro ⟨h, hh, rfl⟩ x
    exact le_add_of_nonneg_right (mul_nonneg he (hh.1 x))
  · intro h
    rcases he.eq_or_lt with heq | hpos
    · subst e
      simp only [sub_zero, one_mul] at h
      have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun x _ => h x).mp
        (hp.2.trans hr.2.symm)
      exact ⟨p, hp, funext fun x => by simpa [blend] using (e x (Finset.mem_univ _)).symm⟩
    refine ⟨fun x => (r x - (1 - e) * p x) / e, ⟨fun x =>
      div_nonneg (sub_nonneg.mpr (h x)) he, ?_⟩, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hr.2,
        mul_one, sub_sub_cancel, div_self hpos.ne']
    · funext x
      simp only [blend, mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

/-- `prop:minimum` The largest supported deficit is attained. -/
theorem cutoff_exists (p r : X → K) (hp : ProbabilityVector p) :
    ∃ c, IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} c := by
  let A := Finset.univ.filter fun g => 0 < p g
  obtain ⟨g,hg⟩ := vector_support hp
  obtain ⟨a,ha,hh⟩ := Finset.exists_max_image A (fun g => 1 - r g / p g)
    ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  refine ⟨_, ⟨a,(Finset.mem_filter.mp ha).2,rfl⟩, ?_⟩
  rintro e ⟨x, hx, rfl⟩
  exact hh x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- `prop:minimum` The supported deficit maximum is the least affected proportion. -/
theorem least_mass (p r : X → K) (cutoff : K) (hp : ProbabilityVector p)
    (hr : ProbabilityVector r)
    (hmax : IsGreatest {e | ∃ g, 0 < p g ∧ e = 1 - r g / p g} cutoff) :
    IsLeast {e | 0 ≤ e ∧ e ≤ 1 ∧ Compatible e p r} cutoff := by
  have hdom (x : X) : (1 - cutoff) * p x ≤ r x := by
    rcases (hp.1 x).eq_or_lt with hz | hpos
    · rw [← hz, mul_zero]
      exact hr.1 x
    have hx : 1 - r x / p x ≤ cutoff := hmax.2 ⟨x,hpos,rfl⟩
    exact (le_div_iff₀ hpos).mp (by linarith)
  have hnn : 0 ≤ cutoff := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => hdom x
    rw [← Finset.mul_sum, hp.2, hr.2, mul_one] at h
    linarith
  obtain ⟨x, hx, e⟩ := hmax.1
  have hhi : cutoff ≤ 1 := e.trans_le (sub_le_self _ (div_nonneg (hr.1 x) hx.le))
  refine ⟨⟨hnn, hhi, (dominance _ _ _ hp hr hnn).mpr hdom⟩, ?_⟩
  rintro y ⟨hy, _, hf⟩
  have h := (le_div_iff₀ hx).mpr ((dominance _ _ _ hp hr hy).mp hf x)
  linarith

lemma max_mass (p q : X → K) (hp : ProbabilityVector p) (hq : ProbabilityVector q) :
    ∑ x, max (p x) (q x) = 1 + distance p q := by
  have h (x : X) : 2 * max (p x) (q x) = p x + q x + |p x - q x| := by
    rcases le_total (p x) (q x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => h x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hp.2, hq.2] at he
  unfold distance
  linarith

/-- `thm:overlap` Overlap is equivalent to a total variation inequality. -/
theorem intersection (p q : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e ∧ e ≤ 1) :
    (∃ r, ProbabilityVector r ∧ Compatible e p r ∧ Compatible e q r) ↔
      (1 - e) * distance p q ≤ e := by
  let u (x : X) := (1 - e) * max (p x) (q x)
  have hsum : ∑ x, u x = (1 - e) * (1 + distance p q) := by
    unfold u
    rw [← Finset.mul_sum, max_mass _ _ hp hq]
  have h := sub_nonneg.mpr he.2
  constructor
  · rintro ⟨r, hr, hpr, hqr⟩
    have hb (x : X) : u x ≤ r x := by
      unfold u
      rw [mul_max_of_nonneg _ _ h]
      exact max_le ((dominance _ _ _ hp hr he.1).mp hpr x)
        ((dominance _ _ _ hq hr he.1).mp hqr x)
    have hl := Finset.sum_le_sum (s := Finset.univ) fun x _ => hb x
    rw [hsum, hr.2] at hl
    linarith
  · intro hx
    let r := fun x => u x + (1 - ∑ y, u y) * p x
    have hdom (x : X) : u x ≤ r x :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (hp.1 x))
    have hr : ProbabilityVector r := by
      refine ⟨fun x => (mul_nonneg h ((hp.1 x).trans (le_max_left _ _))).trans (hdom x), ?_⟩
      simp only [r, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one]
      ring
    exact ⟨r, hr, (dominance _ _ _ hp hr he.1).mpr fun x =>
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h).trans (hdom x),
      (dominance _ _ _ hq hr he.1).mpr fun x =>
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h).trans (hdom x)⟩

/-- `thm:overlap` The positive side attains the total variation distance. -/
theorem attaining_side (p q : X → K) (hp : ProbabilityVector p) (hq : ProbabilityVector q) :
    distance p q = mass p (positiveSide p q) - mass q (positiveSide p q) := by
  rw [mass, mass, ← Finset.sum_sub_distrib, positiveSide, Finset.sum_filter]
  have h (x : X) : (if q x < p x then p x - q x else 0) = max (p x) (q x) - q x := by
    split
    · rename_i he
      rw [max_eq_left he.le]
    · rename_i he
      rw [max_eq_right (not_lt.mp he), sub_self]
  simp only [h, Finset.sum_sub_distrib, max_mass _ _ hp hq, hq.2]
  ring

/-- `thm:overlap` The positive side separates every pair of contaminated laws by the robust gap. -/
theorem robust_gap (p q r s : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e)
    (hr : Compatible e p r) (hs : Compatible e q s) :
    (1 - e) * distance p q - e ≤
      mass r (positiveSide p q) - mass s (positiveSide p q) := by
  obtain ⟨a, ha, rfl⟩ := hr
  obtain ⟨b, hb, rfl⟩ := hs
  let A := positiveSide p q
  have h (u v : X → K) : mass (blend e u v) A =
      (1 - e) * mass u A + e * mass v A := by
    simp only [mass, blend, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [attaining_side _ _ hp hq, h, h]
  linarith [mul_nonneg he (vector_mass ha A).1, mul_le_of_le_one_right he (vector_mass hb A).2]

end RareDiscordance
