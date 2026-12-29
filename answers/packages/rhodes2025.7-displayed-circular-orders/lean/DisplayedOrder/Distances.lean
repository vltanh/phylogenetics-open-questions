import DisplayedOrder.Anchored

namespace DisplayedOrder
open scoped BigOperators

/-- Literal four-leaf tree distances: four pendant edges and one internal edge. -/
noncomputable def quartetDistance (q : Q) (pendant : Taxon4 → ℝ) (t : ℝ)
    (a b : Taxon4) : ℝ :=
  if a = b then 0 else pendant a + pendant b + if side q a = side q b then 0 else t

noncomputable def fourSum (d : Taxon4 → Taxon4 → ℝ) (j : Q) : ℝ :=
  if j.val = 0 then d (quartetTaxon 0) (quartetTaxon 1) + d (quartetTaxon 2) (quartetTaxon 3)
  else if j.val = 1 then d (quartetTaxon 0) (quartetTaxon 2) + d (quartetTaxon 1) (quartetTaxon 3)
  else d (quartetTaxon 0) (quartetTaxon 3) + d (quartetTaxon 1) (quartetTaxon 2)

noncomputable def pendantSum (p : Taxon4 → ℝ) : ℝ :=
  p (quartetTaxon 0) + p (quartetTaxon 1) + p (quartetTaxon 2) + p (quartetTaxon 3)

theorem quartet_four_sum (q j : Q) (p : Taxon4 → ℝ) (t : ℝ) :
    fourSum (quartetDistance q p t) j = pendantSum p + if q = j then 0 else 2*t := by
  fin_cases q <;> fin_cases j <;>
    simp [fourSum, quartetDistance, side, pendantSum, quartetTaxon, Fin.ofNat] <;> ring

noncomputable def mass {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q) (j : Q) : ℝ :=
  ∑ i, if top i = j then w i * len i else 0

noncomputable def meanDistance {I : Type} [Fintype I] (w len : I → ℝ)
    (top : I → Q) (pendant : I → Taxon4 → ℝ) (a b : Taxon4) : ℝ :=
  ∑ i, w i * quartetDistance (top i) (pendant i) (len i) a b

noncomputable def commonSum {I : Type} [Fintype I] (w len : I → ℝ)
    (pendant : I → Taxon4 → ℝ) : ℝ :=
  ∑ i, w i * (pendantSum (pendant i) + ((2 : ℕ) : ℝ) * len i)

theorem mean_four_sum {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (pendant : I → Taxon4 → ℝ) (j : Q) :
    fourSum (meanDistance w len top pendant) j =
      commonSum w len pendant - 2 * mass w len top j := by
  classical
  have hh : fourSum (meanDistance w len top pendant) j =
      ∑ i, w i * fourSum (quartetDistance (top i) (pendant i) (len i)) j := by
    fin_cases j <;> norm_num [fourSum, meanDistance]
    all_goals rw [← Finset.sum_add_distrib]
    all_goals apply Finset.sum_congr rfl; intro i hi; ring
  rw [hh]
  simp only [commonSum, Nat.cast_ofNat, mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [quartet_four_sum]
  by_cases h : top i = j <;> simp [h] <;> ring

theorem mass_nonneg {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ len i) (j : Q) : 0 ≤ mass w len top j := by
  classical
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact mul_nonneg (hw i) (hl i)
  · exact le_rfl

theorem mass_zero_iff {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i) (j : Q) :
    mass w len top j = 0 ↔ ∀ i, top i ≠ j := by
  classical
  constructor
  · intro hz i he
    have hs : w i * len i ≤ mass w len top j := by
      have hh := Finset.single_le_sum (s := (Finset.univ : Finset I))
        (f := fun k => if top k = j then w k * len k else 0)
        (fun k hk => by
          split_ifs
          · exact (mul_pos (hw k) (hl k)).le
          · exact le_rfl) (Finset.mem_univ i)
      simpa [mass,he] using hh
    have hp : 0 < w i * len i := mul_pos (hw i) (hl i)
    linarith
  · intro h
    simp [mass,h]

def MaximumIndex (s : Q → ℝ) (j : Q) : Prop := ∀ k, s k ≤ s j

/-- Once at least one topology is absent, positive mixture distances retain
exactly the absent-topology information, even if several trees share topology. -/
theorem maximum_iff_absent {I : Type} [Fintype I] (w len : I → ℝ)
    (top : I → Q) (pendant : I → Taxon4 → ℝ)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i)
    (missing : Q) (hm : ∀ i, top i ≠ missing) (j : Q) :
    MaximumIndex (fourSum (meanDistance w len top pendant)) j ↔
      ∀ i, top i ≠ j := by
  have hz := (mass_zero_iff w len top hw hl missing).mpr hm
  have hj := mass_nonneg w len top (fun i => (hw i).le) (fun i => (hl i).le) j
  constructor
  · intro h
    have hs := h missing
    rw [mean_four_sum,mean_four_sum,hz] at hs
    apply (mass_zero_iff w len top hw hl j).mp
    linarith
  · intro h k
    have hzj := (mass_zero_iff w len top hw hl j).mpr h
    have hk := mass_nonneg w len top (fun i => (hw i).le) (fun i => (hl i).le) k
    rw [mean_four_sum,mean_four_sum,hzj]
    linarith

/-- Deterministic finite-error decoding of the zero-mass topologies.
Pairwise distance error eta gives four-point-sum error at most 2 eta. -/
theorem robust_absence_test (s observed m : Q → ℝ) (K eta mu tau : ℝ)
    (heta : 0 ≤ eta) (hmu : 0 < mu)
    (hs : ∀ j, s j = K - 2*m j)
    (hm : ∀ j, m j = 0 ∨ mu ≤ m j)
    (hz : ∃ j, m j = 0)
    (herr : ∀ j, |observed j - s j| ≤ 2*eta)
    (htlo : 4*eta ≤ tau) (hthi : tau < 2*mu - 4*eta) (j : Q) :
    (∀ k, observed k - observed j ≤ tau) ↔ m j = 0 := by
  obtain ⟨z,hz⟩ := hz
  have e_j := abs_le.mp (herr j)
  constructor
  · intro h
    rcases hm j with h0 | hp
    · exact h0
    · have e_z := abs_le.mp (herr z)
      have hh := h z
      rw [hs j] at e_j
      rw [hs z,hz] at e_z
      linarith
  · intro hj k
    have e_k := abs_le.mp (herr k)
    have hn : 0 ≤ m k := by
      rcases hm k with h0 | hp
      · rw [h0]
      · linarith
    rw [hs j,hj] at e_j
    rw [hs k] at e_k
    linarith

/-- An explicit bad-switching concentration bound. This is the algebraic part
of the parameter-uniform converse, with the model's switching probabilities
and per-tree contrasts substituted in the manuscript. -/
theorem concentrated_violation {I : Type} [Fintype I] [DecidableEq I]
    (w g : I → ℝ) (i0 : I) (M r eta : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hg0 : g i0 ≤ -2) (hgood : ∀ i, i ≠ i0 → g i ≤ 2*M)
    (hM : 0 ≤ M) (hw0 : 1-r*eta ≤ w i0) :
    ∑ i, w i * g i ≤ -2 + 2*(M+1)*r*eta := by
  have hs : (∑ i ∈ (Finset.univ : Finset I).erase i0, w i) = 1-w i0 := by
    have hh := Finset.sum_erase_add (s := (Finset.univ : Finset I)) w (Finset.mem_univ i0)
    rw [hsum] at hh
    linarith
  have hb : (∑ i ∈ (Finset.univ : Finset I).erase i0, w i * g i) ≤
      (∑ i ∈ (Finset.univ : Finset I).erase i0, w i) * (2*M) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi0 := (Finset.mem_erase.mp hi).1
    exact mul_le_mul_of_nonneg_left (hgood i hi0) (hw i)
  have h0 : w i0 * g i0 ≤ -2*w i0 := by nlinarith [hw i0]
  have hwhole := Finset.sum_erase_add (s := (Finset.univ : Finset I))
    (fun i => w i * g i) (Finset.mem_univ i0)
  rw [hs] at hb
  have hcoef : 0 ≤ 2*(M+1) := by linarith
  have he := mul_le_mul_of_nonneg_left hw0 hcoef
  nlinarith

theorem explicit_violation (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    -2 + 2*(M+1)*r*(1/(4*r*(M+1))) = -(3/2 : ℝ) := by
  have hMp : M+1 ≠ 0 := by linarith
  have hrn : r ≠ 0 := ne_of_gt hr
  field_simp [hrn,hMp]
  <;> ring

theorem four_sum_error (d observed : Taxon4 → Taxon4 → ℝ) (eta : ℝ)
    (h : ∀ a b, |observed a b - d a b| ≤ eta) (j : Q) :
    |fourSum observed j - fourSum d j| ≤ 2*eta := by
  have bound (a b c e : Taxon4) :
      |(observed a b + observed c e) - (d a b + d c e)| ≤ 2*eta := by
    calc
      _ = |(observed a b-d a b)+(observed c e-d c e)| := by congr 1; ring
      _ ≤ |observed a b-d a b|+|observed c e-d c e| := abs_add_le _ _
      _ ≤ 2*eta := by linarith [h a b,h c e]
  fin_cases j <;> exact bound _ _ _ _

theorem bernoulli_survival (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (r : ℕ) :
    1-(r:ℝ)*eta ≤ (1-eta)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
      have hp := mul_nonneg (mul_nonneg hr h0) h0
      have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
      rw [pow_succ]
      push_cast
      nlinarith

end DisplayedOrder
