module
public import SparseConsensus.Scores

public section
open scoped Classical

namespace SparseConsensus

theorem eligible_up {S : Set Point} {I J : ℕ} {p : Point}
    (hp : Eligible S I J p) : Eligible S (I + 1) J p :=
  ⟨hp.1, le_trans hp.2.1 (Nat.le_succ I), hp.2.2⟩

theorem eligible_left {S : Set Point} {I J : ℕ} {p : Point}
    (hp : Eligible S I J p) : Eligible S I (J + 1) p :=
  ⟨hp.1, hp.2.1, le_trans hp.2.2 (Nat.le_succ J)⟩

theorem boundary_member_up {S : Set Point} {I J : ℕ} {p : Point}
    (hdiag : (I + 1, J + 1) ∉ S)
    (hp : Eligible S (I + 1) (J + 1) p) (hcol : p.2 = J + 1) :
    Eligible S I (J + 1) p := by
  refine ⟨hp.1, ?_, hp.2.2⟩
  by_contra hrow
  have heq : p = (I + 1, J + 1) := Prod.ext (by have := hp.2.1; omega) hcol
  exact hdiag (heq ▸ hp.1)

theorem boundary_up_iff {S : Set Point} {I J : ℕ}
    (hdiag : (I + 1, J + 1) ∉ S) :
    HasBoundary S (I + 1) (J + 1) ↔ HasBoundary S I (J + 1) := by
  constructor
  · rintro ⟨p, hp, hcol⟩
    exact ⟨p, boundary_member_up hdiag hp hcol, hcol⟩
  · rintro ⟨p, hp, hcol⟩
    exact ⟨p, eligible_up hp, hcol⟩

theorem preferred_up {S : Set Point} {I J : ℕ} {p : Point}
    (hdiag : (I + 1, J + 1) ∉ S) (hp : Preferred S I (J + 1) p) :
    Preferred S (I + 1) (J + 1) p := by
  refine ⟨eligible_up hp.1, ?_, ?_⟩
  · intro hb
    rcases hp.2.1 ((boundary_up_iff hdiag).mp hb) with ⟨hcol, hmax⟩
    refine ⟨hcol, ?_⟩
    intro q hq hqc
    exact hmax q (boundary_member_up hdiag hq hqc) hqc
  · intro hn
    have hnprev : ¬HasBoundary S I (J + 1) :=
      fun h => hn ((boundary_up_iff hdiag).mpr h)
    rcases hp.2.2 hnprev with ⟨hmin, hmax⟩
    constructor
    · intro q hq
      by_cases hrow : q.1 ≤ I
      · exact hmin q ⟨hq.1, hrow, hq.2.2⟩
      · have hpI := hp.1.2.1
        omega
    · intro q hq heq
      exact hmax q ⟨hq.1, by simpa [heq] using hp.1.2.1, hq.2.2⟩ heq

theorem left_candidate {S : Set Point} {I J : ℕ} {p : Point}
    (hdiag : (I + 1, J + 1) ∉ S)
    (hn : ¬∃ q, Eligible S I (J + 1) q)
    (hp : Eligible S (I + 1) (J + 1) p) :
    p.1 = I + 1 ∧ Eligible S (I + 1) J p := by
  have hrow : p.1 = I + 1 := by
    by_contra hneq
    apply hn
    exact ⟨p, hp.1, by have := hp.2.1; omega, hp.2.2⟩
  refine ⟨hrow, hp.1, hp.2.1, ?_⟩
  by_contra hcol
  have heq : p = (I + 1, J + 1) :=
    Prod.ext hrow (by have := hp.2.2; omega)
  exact hdiag (heq ▸ hp.1)

theorem preferred_left {S : Set Point} {I J : ℕ} {p : Point}
    (hdiag : (I + 1, J + 1) ∉ S)
    (hn : ¬∃ q, Eligible S I (J + 1) q)
    (hp : Preferred S (I + 1) J p) :
    Preferred S (I + 1) (J + 1) p := by
  have hpel := eligible_left hp.1
  have hpr := (left_candidate hdiag hn hpel).1
  have hncol : ¬HasBoundary S (I + 1) (J + 1) := by
    rintro ⟨q, hq, hcol⟩
    have hqc := (left_candidate hdiag hn hq).2.2.2
    omega
  refine ⟨hpel, fun h => False.elim (hncol h), ?_⟩
  intro _
  constructor
  · intro q hq
    have hqr := (left_candidate hdiag hn hq).1
    omega
  · intro q hq hrow
    have hql := (left_candidate hdiag hn hq).2
    by_cases hb : HasBoundary S (I + 1) J
    · have hpc := (hp.2.1 hb).1
      simpa [hpc] using hql.2.2
    · exact (hp.2.2 hb).2 q hql hrow

/-- The dense first-endpoint walk satisfies the boundary-sensitive selector. -/
theorem dense_first_preferred {S : Set Point} {I J : ℕ} {p : Point}
    (h : DenseFirst S I J p) : Preferred S I J p := by
  induction h with
  | @diagonal I J hmem =>
      refine ⟨⟨hmem, le_rfl, le_rfl⟩, ?_, ?_⟩
      · intro _
        exact ⟨rfl, fun q hq _ => hq.2.1⟩
      · intro hn
        exact False.elim (hn ⟨(I + 1, J + 1), ⟨hmem, le_rfl, le_rfl⟩, rfl⟩)
  | up hdiag _ _ ih => exact preferred_up hdiag ih
  | left hdiag hn _ ih => exact preferred_left hdiag hn ih

/-- The selector specifies one endpoint, including every score tie. -/
theorem preferred_unique {S : Set Point} {I J : ℕ} {p q : Point}
    (hp : Preferred S I J p) (hq : Preferred S I J q) : p = q := by
  by_cases hb : HasBoundary S I J
  · rcases hp.2.1 hb with ⟨hpc, hpm⟩
    rcases hq.2.1 hb with ⟨hqc, hqm⟩
    exact Prod.ext (le_antisymm (hqm p hp.1 hpc) (hpm q hq.1 hqc))
      (hpc.trans hqc.symm)
  · rcases hp.2.2 hb with ⟨hpr, hpc⟩
    rcases hq.2.2 hb with ⟨hqr, hqc⟩
    have hr : p.1 = q.1 := le_antisymm (hpr q hq.1) (hqr p hp.1)
    exact Prod.ext hr (le_antisymm (hqc p hp.1 hr) (hpc q hq.1 hr.symm))

theorem dense_first_exists (S : Set Point)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) (I J : ℕ)
    (hne : ∃ p, Eligible S I J p) : ∃ p, DenseFirst S I J p := by
  classical
  induction I generalizing J with
  | zero =>
      rcases hne with ⟨p, hp⟩
      have hpositive := (hpos p hp.1).1
      have hzero := hp.2.1
      omega
  | succ I ih =>
      induction J with
      | zero =>
          rcases hne with ⟨p, hp⟩
          have hpositive := (hpos p hp.1).2
          have hzero := hp.2.2
          omega
      | succ J jh =>
          by_cases hd : (I + 1, J + 1) ∈ S
          · exact ⟨(I + 1, J + 1), DenseFirst.diagonal hd⟩
          · by_cases hu : ∃ p, Eligible S I (J + 1) p
            · rcases ih (J + 1) hu with ⟨p, hp⟩
              exact ⟨p, DenseFirst.up hd hu hp⟩
            · obtain ⟨q, hq⟩ := hne
              have hleft : ∃ p, Eligible S (I + 1) J p :=
                ⟨q, (left_candidate hd hu hq).2⟩
              rcases jh hleft with ⟨p, hp⟩
              exact ⟨p, DenseFirst.left hd hu hp⟩

/-- Exact characterization of diagonal/up/left traceback at every prefix box. -/
theorem dense_first_iff_preferred (S : Set Point)
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) (I J : ℕ) (p : Point) :
    DenseFirst S I J p ↔ Preferred S I J p := by
  constructor
  · exact dense_first_preferred
  · intro hp
    rcases dense_first_exists S hpos I J ⟨p, hp.1⟩ with ⟨q, hq⟩
    have heq := preferred_unique hp (dense_first_preferred hq)
    simpa [heq] using hq

/-- Repeated sparse endpoint choices reproduce the entire dense matched-pair list. -/
theorem sparse_trace_iff_dense (E : Finset Point) (w : Point → ℚ)
    (hpos : PositiveCoordinates E) (I J : ℕ) (l : List Point) :
    SparseTrace E w I J l ↔ DenseTrace E w I J l := by
  have hmaxpos : ∀ I J p, p ∈ Maximizers E w I J → 0 < p.1 ∧ 0 < p.2 :=
    fun _ _ p hp => hpos p hp.1
  constructor
  · intro h
    induction h with
    | empty hz => exact DenseTrace.empty hz
    | @step I J p tail hv hp _ ih =>
        exact DenseTrace.step hv
          ((dense_first_iff_preferred _ (hmaxpos I J) I J p).mpr hp) ih
  · intro h
    induction h with
    | empty hz => exact SparseTrace.empty hz
    | step hv hp _ ih => exact SparseTrace.step hv (dense_first_preferred hp) ih

end SparseConsensus
