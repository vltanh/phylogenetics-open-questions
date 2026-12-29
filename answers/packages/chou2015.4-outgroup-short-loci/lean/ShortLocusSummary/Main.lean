module

public import ShortLocusSummary.Margin
public import ShortLocusSummary.RootedProfile

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ShortLocusSummary

/-- The four-taxon NJ criterion equals a constant minus twice the
matching split's frequency. -/
theorem nj_quartet_criterion
    (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (i j : Taxon)
    (hm : mate q i = j) :
    njCriterion p i j = -6 - 2 * p q := by
  have hn := hp.2
  simp only [Fin.sum_univ_three] at hn
  subst j
  fin_cases q <;> fin_cases i <;>
    norm_num [njCriterion, internodeDistance, mate, Fin.sum_univ_four,
      Fin.sum_univ_three, Fin.add_def, Fin.sub_def] <;>
    linarith

theorem quartet_modes
    (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (hq : strictMode p q) :
    (∀ r, r ≠ q → astralScore p r < astralScore p q) ∧
    (∀ i j : Taxon, i ≠ j →
      ((∀ a b : Taxon, a ≠ b → njCriterion p i j ≤ njCriterion p a b)
        ↔ mate q i = j)) := by
  have exists_mate (i j : Taxon) (hne : i ≠ j) : ∃ r, mate r i = j := by
    revert i j
    decide +kernel
  have mate_ne (r : Quartet) (i : Taxon) : i ≠ mate r i := by
    revert r i
    decide +kernel
  refine ⟨hq, ?_⟩
  intro i j hij
  obtain ⟨r, hr⟩ := exists_mate i j hij
  constructor
  · intro h
    by_contra hdiff
    have hne : r ≠ q := fun h => hdiff (h ▸ hr)
    have hcrit := h i (mate q i) (mate_ne q i)
    rw [nj_quartet_criterion p hp r i j hr, nj_quartet_criterion p hp q i _ rfl] at hcrit
    linarith [hq r hne]
  · intro heq a b hab
    obtain ⟨u, hu⟩ := exists_mate a b hab
    rw [nj_quartet_criterion p hp q i j heq, nj_quartet_criterion p hp u a b hu]
    by_cases h : u = q
    · simp [h]
    · linarith [hq u h]

theorem mode_equivalence
    (p : Quartet → ℝ) (hp : isLaw p) (q : Quartet) (hq : strictMode p q) :
    (∀ r, r ≠ q → astralScore p r < astralScore p q) ∧
    (∀ i j : Taxon, i ≠ j →
      ((∀ a b : Taxon, a ≠ b → njCriterion p i j ≤ njCriterion p a b)
        ↔ mate q i = j)) ∧
    (∀ r, r ≠ q → ingroupProfile (p r) < ingroupProfile (p q)) ∧
    (∀ r root, (r, root) ≠ (q, RootEdge.pendant 3) →
      fullProfile p r root < fullProfile p q (.pendant 3)) := by
  have hsum := hp.2
  simp only [Fin.sum_univ_three] at hsum
  have hthird : 1 / 3 < p q := by
    fin_cases q
    · change strictMode p 0 at hq
      change 1 / 3 < p 0
      linarith [hq 1 (by decide), hq 2 (by decide)]
    · change strictMode p 1 at hq
      change 1 / 3 < p 1
      linarith [hq 0 (by decide), hq 2 (by decide)]
    · change strictMode p 2 at hq
      change 1 / 3 < p 2
      linarith [hq 0 (by decide), hq 1 (by decide)]
  have hq1 : p q ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun r _ => hp.1 r) (Finset.mem_univ q)
  have horder (r : Quartet) (hn : r ≠ q) : ingroupProfile (p r) < ingroupProfile (p q) :=
    ingroup_profile_order (p q) (p r) (hp.1 r) hthird (hq r hn) hq1
  exact ⟨(quartet_modes p hp q hq).1, (quartet_modes p hp q hq).2,
    horder, full_profile_order p hp q horder⟩

/-- The exponential bound implies eventual correct selection of the
specified mode under any sequence law with the stated prefix bounds. -/
theorem eventual_mode
    (law : Measure (ℕ → Quartet)) [IsProbabilityMeasure law]
    (target : Quartet) (δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ m : ℕ,
      law {sample | ∃ q : Quartet, q ≠ target ∧
        counts (fun j : Fin m => sample j.val) target ≤
          counts (fun j : Fin m => sample j.val) q}
      ≤ ENNReal.ofReal (2 * Real.exp (-(m : ℝ) * δ^2 / 2))) :
    ∀ᵐ sample ∂law, ∃ first : ℕ, ∀ m : ℕ, first ≤ m →
      ∀ q : Quartet, q ≠ target →
        counts (fun j : Fin m => sample j.val) q <
          counts (fun j : Fin m => sample j.val) target := by
  let bad (m : ℕ) : Set (ℕ → Quartet) :=
    {sample | ∃ q : Quartet, q ≠ target ∧
      counts (fun j : Fin m => sample j.val) target ≤
        counts (fun j : Fin m => sample j.val) q}
  have hs : Summable (fun m : ℕ => 2 * Real.exp (-(m : ℝ) * δ^2 / 2)) := by
    have hexp := Real.summable_exp_nat_mul_iff.mpr
      (neg_neg_of_pos (show 0 < δ^2 / 2 by positivity))
    simpa only [show ∀ m : ℕ, -(m : ℝ) * δ^2 / 2 = (m : ℝ) * -(δ^2 / 2)
      from fun _ => by ring] using hexp.mul_left 2
  have hsum : (∑' m, law (bad m)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum bound)
  filter_upwards [ae_eventually_notMem (μ := law) hsum] with sample hs
  rcases Filter.eventually_atTop.1 hs with ⟨first, hfirst⟩
  exact ⟨first, fun m hm q hq => lt_of_not_ge (fun h => hfirst m hm ⟨q, hq, h⟩)⟩

theorem sharp_margin
    (t : ℝ) (ht : 0 < t) (target rival : Quartet) (hne : rival ≠ target) :
    ∃ joint : Quartet → Quartet → ℝ,
      isLaw (fun p : Quartet × Quartet => joint p.1 p.2) ∧
      firstMarginal joint = quartetMass t target ∧
      mismatch joint = (1 - Real.exp (-t)) / 2 ∧
      secondMarginal joint target = secondMarginal joint rival ∧
      (∀ q, q ≠ target → q ≠ rival →
        secondMarginal joint q < secondMarginal joint target) := by
  classical
  let e := Real.exp (-t)
  let moved := (1 - e) / 2
  let joint (q r : Quartet) : ℝ :=
    if q = target ∧ r = rival then moved
    else if q = r then quartetMass t target q - (if q = target then moved else 0)
    else 0
  have he : 0 < e := Real.exp_pos _
  have he1 : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hm : 0 ≤ moved := by dsimp [moved]; linarith
  have hnonneg : ∀ q r, 0 ≤ joint q r := by
    intro q r
    by_cases hqr : q = r
    · subst r
      by_cases hq : q = target
      · subst q
        simp [joint, quartetMass, hne.symm, ← show e = Real.exp (-t) from rfl]
        dsimp [moved]
        linarith
      · simp [joint, quartetMass, hq, Ne.symm hq, ← show e = Real.exp (-t) from rfl]
        positivity
    · by_cases hshift : q = target ∧ r = rival
      · simpa [joint, hshift] using hm
      · simp [joint, hshift, hqr]
  have hrow : firstMarginal joint = quartetMass t target := by
    funext q
    by_cases hq : q = target
    · subst q
      have hj : ∀ r, joint target r =
          (if r = target then quartetMass t target target - moved else 0) +
          (if r = rival then moved else 0) := by
        intro r
        by_cases hr : r = target <;> by_cases hr' : r = rival
        · exact (hne (hr'.symm.trans hr)).elim
        all_goals simp [joint, hr, hr', hne, hne.symm, Ne.symm]
      simp [firstMarginal, hj, Finset.sum_add_distrib]
    · have hj : ∀ r, joint q r = if r = q then quartetMass t target q else 0 := by
        intro r
        by_cases hr : r = q <;> simp [joint, hq, hr, Ne.symm]
      simp [firstMarginal, hj]
  have hcol (r : Quartet) : secondMarginal joint r =
      quartetMass t target r - (if r = target then moved else 0) +
      (if r = rival then moved else 0) := by
    have hj : ∀ q, joint q r =
        (if q = r then quartetMass t target r - (if r = target then moved else 0) else 0) +
        (if q = target then if r = rival then moved else 0 else 0) := by
      intro q
      by_cases hq : q = r
      · subst q
        by_cases hr : r = target
        · subst r
          simp [joint, hne.symm]
        · simp [joint, hr]
      · by_cases htgt : q = target <;> by_cases hr : r = rival <;>
          simp [joint, hq, htgt, hr, hne, hne.symm]
        all_goals simp_all
    simp [secondMarginal, hj, Finset.sum_add_distrib]
  have hmass : ∑ q, quartetMass t target q = 1 := by
    have hq : ∀ q, quartetMass t target q =
        (1 / 3 : ℝ) * e + (if q = target then 1 - e else 0) := by
      intro q
      by_cases h : q = target <;> simp [quartetMass, h, Ne.symm, e]; ring
    simp [hq, Finset.sum_add_distrib]
  have herr : mismatch joint = moved := by
    have hj : ∀ q r, (if r = q then 0 else joint q r) =
        if q = target then (if r = rival then moved else 0) else 0 := by
      intro q r
      by_cases hq : q = target
      · subst q
        by_cases hr : r = target
        · subst r
          simp [hne.symm]
        · by_cases hv : r = rival <;> simp [joint, hr, hv, hne, Ne.symm]
      · by_cases hr : r = q <;> simp [joint, hq, hr, Ne.symm]
    simp [mismatch, hj, Finset.sum_ite_irrel]
  refine ⟨joint, ⟨fun qr => hnonneg qr.1 qr.2, ?_⟩, hrow, herr, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun q _ => congrFun hrow q).trans hmass
  · rw [hcol, hcol]
    simp [quartetMass, hne, hne.symm, moved, e]
    ring
  · intro q hqt hqr
    rw [hcol, hcol]
    simp [quartetMass, hqt, hqt.symm, hqr, hne.symm,
      ← show e = Real.exp (-t) from rfl]
    dsimp [moved]
    linarith

end ShortLocusSummary
