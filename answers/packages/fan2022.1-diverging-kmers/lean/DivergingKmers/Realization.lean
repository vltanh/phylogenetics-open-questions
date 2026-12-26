import DivergingKmers.PairLaw
import DivergingKmers.Covariance

/-! Realization of the covariance polynomial by the actual finite iid pair law.

Every expectation below is the finite sum against `pairIID`, whose weights and
normalization are derived in `PairLaw`.  No independence, moment, covariance, or
mean-square conclusion is supplied as an extra hypothesis.  `finiteLag_eq_lagSum`
identifies the finite-sample statistic with the lag sums used by the spectrum
reconstruction.
-/

noncomputable section
open scoped BigOperators symmDiff
namespace DivergingKmers

/-- An offset `r : Fin R` denotes the positive lag `r.val + 1`. -/
def finiteEdge {L R : ℕ} (i : Fin L) (r : Fin R) : Finset (Fin (L + R)) :=
  {⟨i.val, by omega⟩, ⟨i.val + (r.val + 1), by omega⟩}

def finiteLag {L R : ℕ} (x : Fin (L + R) → Bool) (r : Fin R) : ℝ :=
  ∑ i : Fin L, character (finiteEdge i r) x

def lagProduct {L R : ℕ} (r : Fin R) (z : Fin (L + R) → Bool × Bool) : ℝ :=
  finiteLag (fun i => (z i).1) r * finiteLag (fun i => (z i).2) r

/-- The statistic estimates the squared pair correlation. -/
def actualAverage {L R : ℕ} (z : Fin (L + R) → Bool × Bool) : ℝ :=
  (∑ r : Fin R, lagProduct r z) / ((R : ℝ) * L)

/-- Only the first `N` coordinates will be used; the extension is deterministic. -/
def extendSample {N : ℕ} (x : Fin N → Bool) (i : ℕ) : Bool :=
  if h : i < N then x ⟨i, h⟩ else false

@[simp] theorem extendSample_apply {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    extendSample x i.val = x i := by
  simp [extendSample, i.isLt]

theorem finiteEdge_image {L R : ℕ} (i : Fin L) (r : Fin R) :
    (finiteEdge i r).image Fin.val = edge i.val (r.val + 1) := by
  simp [finiteEdge, edge]

@[simp] theorem finiteEdge_card {L R : ℕ} (i : Fin L) (r : Fin R) :
    (finiteEdge i r).card = 2 := by
  have h := Finset.card_image_of_injective (finiteEdge i r) Fin.val_injective
  rw [finiteEdge_image, edge_card i.val (r.val + 1) (by omega)] at h
  exact h.symm

@[simp] theorem finiteEdge_eq_iff {L R : ℕ} (i j : Fin L) (r : Fin R) :
    finiteEdge i r = finiteEdge j r ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    apply edge_injective (r.val + 1) (by omega)
    simpa only [finiteEdge_image] using congrArg (Finset.image Fin.val) h
  · rintro rfl
    rfl

theorem finiteEdge_symmDiff_image {L R : ℕ} (i p : Fin L) (r s : Fin R) :
    (finiteEdge i r ∆ finiteEdge p s).image Fin.val =
      edge i.val (r.val + 1) ∆ edge p.val (s.val + 1) := by
  rw [Finset.image_symmDiff _ _ Fin.val_injective,
    finiteEdge_image, finiteEdge_image]

theorem finiteEdge_character {L R : ℕ} (i : Fin L) (r : Fin R)
    (x : Fin (L + R) → Bool) :
    character (finiteEdge i r) x =
      sign (x ⟨i.val, by omega⟩) *
        sign (x ⟨i.val + (r.val + 1), by omega⟩) := by
  have hne : (⟨i.val, by omega⟩ : Fin (L + R)) ≠
      ⟨i.val + (r.val + 1), by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_mk] at hv
    omega
  simp [character, finiteEdge, hne]

/-- The finite statistic is the actual lag sum, not an abstract moment variable. -/
theorem finiteLag_eq_lagSum {L R : ℕ} (x : Fin (L + R) → Bool) (r : Fin R) :
    finiteLag x r = lagSum (extendSample x) L (r.val + 1) := by
  unfold finiteLag lagSum
  rw [← Fin.sum_univ_eq_sum_range _ L]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteEdge_character]
  have hi : i.val < L + R := by omega
  have hir : i.val + (r.val + 1) < L + R := by omega
  simp [extendSample, hi, hir]

private theorem expect_div {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (f : Ω → ℝ) (c : ℝ) :
    expect P (fun z => f z / c) = expect P f / c := by
  unfold expect
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Two finite edge characters have exactly the product-law second moment. -/
theorem finite_edge_moment (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L R : ℕ} (i j : Fin L) (r : Fin R) :
    expect (pairIID (I := Fin (L + R)) ρ hρ0 hρ1)
      (fun z => character (finiteEdge i r) (fun q => (z q).1) *
        character (finiteEdge j r) (fun q => (z q).2)) =
      if i = j then ρ ^ 2 else 0 := by
  simpa only [finiteEdge_eq_iff, finiteEdge_card] using
    iid_character_moment ρ hρ0 hρ1 (finiteEdge i r) (finiteEdge j r)

/-- Transport the finite character identity to the natural-index polynomial. -/
theorem finite_four_moment (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L R : ℕ} (i p j u : Fin L) (r s : Fin R) :
    expect (pairIID (I := Fin (L + R)) ρ hρ0 hρ1) (fun z =>
      character (finiteEdge i r) (fun q => (z q).1) *
      character (finiteEdge j r) (fun q => (z q).2) *
      character (finiteEdge p s) (fun q => (z q).1) *
      character (finiteEdge u s) (fun q => (z q).2)) =
      fourthMoment ρ i.val (r.val + 1) p.val (s.val + 1) j.val u.val := by
  have heq : (finiteEdge i r ∆ finiteEdge p s = finiteEdge j r ∆ finiteEdge u s) ↔
      (edge i.val (r.val + 1) ∆ edge p.val (s.val + 1) =
        edge j.val (r.val + 1) ∆ edge u.val (s.val + 1)) := by
    constructor
    · intro h
      simpa only [finiteEdge_symmDiff_image] using congrArg (Finset.image Fin.val) h
    · intro h
      apply (Finset.image_inj Fin.val_injective).mp
      simpa only [finiteEdge_symmDiff_image] using h
  have hcard : (finiteEdge i r ∆ finiteEdge p s).card =
      (edge i.val (r.val + 1) ∆ edge p.val (s.val + 1)).card := by
    have h := Finset.card_image_of_injective
      (finiteEdge i r ∆ finiteEdge p s) Fin.val_injective
    rw [finiteEdge_symmDiff_image] at h
    exact h.symm
  simpa only [heq, hcard, fourthMoment, moment] using
    iid_four_character_moment ρ hρ0 hρ1
      (finiteEdge i r) (finiteEdge j r) (finiteEdge p s) (finiteEdge u s)

theorem lagProduct_mean (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L R : ℕ} (r : Fin R) :
    expect (pairIID (I := Fin (L + R)) ρ hρ0 hρ1) (lagProduct r) =
      (L : ℝ) * ρ ^ 2 := by
  unfold lagProduct finiteLag
  simp_rw [Finset.sum_mul, Finset.mul_sum, expect_sum, finite_edge_moment]
  simp [nsmul_eq_mul]

private theorem lagProduct_mul_expansion {L R : ℕ} (r s : Fin R)
    (z : Fin (L + R) → Bool × Bool) :
    lagProduct r z * lagProduct s z =
      ∑ i : Fin L, ∑ p : Fin L, ∑ j : Fin L, ∑ u : Fin L,
        character (finiteEdge i r) (fun q => (z q).1) *
        character (finiteEdge j r) (fun q => (z q).2) *
        character (finiteEdge p s) (fun q => (z q).1) *
        character (finiteEdge u s) (fun q => (z q).2) := by
  let term (t : Fin R) (proj : Bool × Bool → Bool) (i : Fin L) :=
    character (finiteEdge i t) (fun q => proj (z q))
  change ((∑ i, term r Prod.fst i) * (∑ j, term r Prod.snd j)) *
    ((∑ p, term s Prod.fst p) * (∑ u, term s Prod.snd u)) = _
  rw [Fintype.sum_mul_sum (term r Prod.fst) (term r Prod.snd),
    Fintype.sum_mul_sum (term s Prod.fst) (term s Prod.snd)]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  dsimp [term]
  ring

private theorem sum_fin_pair (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j := by
  calc
    _ = ∑ i : Fin n, ∑ j ∈ Finset.range n, f i j :=
      Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (f i) n)
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, f i j) n

theorem lagProduct_second_moment (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L R : ℕ} (r s : Fin R) :
    expect (pairIID (I := Fin (L + R)) ρ hρ0 hρ1)
      (fun z => lagProduct r z * lagProduct s z) =
      covariancePolynomial ρ L (r.val + 1) (s.val + 1) + (L : ℝ)^2 * ρ^4 := by
  simp_rw [lagProduct_mul_expansion, expect_sum, finite_four_moment]
  have hinner (i p : Fin L) :
      (∑ j : Fin L, ∑ u : Fin L,
        fourthMoment ρ i (r.val + 1) p (s.val + 1) j u) =
        fiberMoment ρ L i (r.val + 1) p (s.val + 1) :=
    sum_fin_pair L _
  simp_rw [hinner]
  rw [sum_fin_pair L (fun i p => fiberMoment ρ L i (r.val + 1) p (s.val + 1))]
  unfold covariancePolynomial
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The polynomial is the actual covariance, derived from the iid law. -/
theorem lagProduct_covariance (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1)
    {L R : ℕ} (r s : Fin R) :
    expect (pairIID (I := Fin (L + R)) ρ hρ0 hρ1)
      (fun z => (lagProduct r z - (L : ℝ) * ρ^2) *
        (lagProduct s z - (L : ℝ) * ρ^2)) =
      covariancePolynomial ρ L (r.val + 1) (s.val + 1) := by
  have hfun : (fun z : Fin (L + R) → Bool × Bool =>
      (lagProduct r z - (L : ℝ) * ρ^2) * (lagProduct s z - (L : ℝ) * ρ^2)) =
      (fun z => lagProduct r z * lagProduct s z -
        ((L : ℝ) * ρ^2) * lagProduct r z -
        ((L : ℝ) * ρ^2) * lagProduct s z + ((L : ℝ) * ρ^2)^2) := by
    funext z
    ring
  rw [hfun, expect_add, expect_sub, expect_sub, expect_smul, expect_smul,
    expect_const, lagProduct_second_moment, lagProduct_mean, lagProduct_mean]
  ring

/-- Exact mean of the observed finite-sample statistic. -/
theorem actual_mean (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      actualAverage = ρ^2 := by
  have hLn : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hRn : (R : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hR)
  unfold actualAverage
  rw [expect_div, expect_sum]
  simp_rw [lagProduct_mean]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLn, hRn]
  <;> ring

private theorem actual_centered {L R : ℕ} (z : Fin (L + R) → Bool × Bool)
    (ρ : ℝ) (hL : 0 < L) (hR : 0 < R) :
    actualAverage z - ρ^2 =
      (∑ r : Fin R, (lagProduct r z - (L : ℝ) * ρ^2)) / ((R : ℝ) * L) := by
  have hLn : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  have hRn : (R : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hR)
  simp only [actualAverage, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hLn, hRn]
  <;> ring

/-- Complete bridge from the normalized finite iid law to the covariance bound. -/
theorem actual_mean_square_identity (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) = averagedVariancePolynomial ρ L R := by
  have hsquare (z : Fin (L + R) → Bool × Bool) :
      (actualAverage z - ρ^2)^2 =
        (∑ r : Fin R, ∑ s : Fin R,
          (lagProduct r z - (L : ℝ)*ρ^2) *
            (lagProduct s z - (L : ℝ)*ρ^2)) / ((R : ℝ)*L)^2 := by
    rw [actual_centered z ρ hL hR, div_pow, pow_two, Fintype.sum_mul_sum]
  simp_rw [hsquare, expect_div, expect_sum, lagProduct_covariance]
  unfold averagedVariancePolynomial
  rw [sum_fin_pair R (fun r s => covariancePolynomial ρ L (r + 1) (s + 1))]

theorem actual_mean_square_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) :
    expect (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => (actualAverage z - ρ^2)^2) ≤ 3/(R : ℝ) + 4/(L : ℝ) := by
  rw [actual_mean_square_identity ρ hρ0 hρ1 L R hL hR]
  exact averaged_variance_bound ρ hρ0 hρ1 L R hL hR

theorem actual_tail_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    eventMass (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => ε ≤ |actualAverage z - ρ^2|) ≤
      (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  exact (finite_chebyshev _ actualAverage (ρ^2) ε hε).trans
    (div_le_div_of_nonneg_right
      (actual_mean_square_bound ρ hρ0 hρ1 L R hL hR) (sq_nonneg ε))

/-- Clipping the estimate to the parameter range cannot worsen its tail bound. -/
theorem actual_clipped_tail_bound (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L R : ℕ) (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    eventMass (pairIID (I := Fin (L + R)) ρ (by linarith) hρ1)
      (fun z => ε ≤ |max 0 (min 1 (actualAverage z)) - ρ^2|) ≤
      (3/(R : ℝ) + 4/(L : ℝ)) / ε^2 := by
  have htarget : ρ^2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  apply (event_mono _ _ _ (fun z hz =>
    hz.trans (clip_error (actualAverage z) (ρ^2) (sq_nonneg ρ) htarget))).trans
  exact actual_tail_bound ρ hρ0 hρ1 L R hL hR ε hε

end DivergingKmers
