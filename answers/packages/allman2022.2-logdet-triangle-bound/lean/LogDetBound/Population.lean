module

public import LogDetBound.PopulationDefs
public import LogDetBound.Triangle
public import LogDetBound.Marginal

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

theorem attempt_range {lo hi : ℝ} (a : Opportunity lo hi) (h : lo ≤ hi)
    (t : ℝ) (ht : hi ≤ t) : lo ≤ attempt a t ∧ attempt a t ≤ t := by
  unfold attempt
  cases he : a.hit with
  | none => exact ⟨h.trans ht,le_rfl⟩
  | some s =>
    have hs := a.window s he
    exact ⟨hs.1,hs.2.trans ht⟩

theorem attempt_min {lo hi : ℝ} (a : Opportunity lo hi) (c : ℝ → ℝ) (hc : StrictMono c)
    (s t : ℝ) (hs : hi ≤ s) (ht : s ≤ t) :
    c (attempt a s) = min (c (attempt a t)) (c s) := by
  unfold attempt
  cases he : a.hit with
  | none => exact (min_eq_right (hc.monotone ht)).symm
  | some w => exact (min_eq_left (hc.monotone ((a.window w he).2.trans hs))).symm

omit [DecidableEq ι] in
theorem path_draw (u : PathSample ι) :
    ∃ d : Draw ι, d.rate = u.rate ∧ d.γ = u.γ ∧
    (∀ i, outgroupTime d i = u.clock (crossMerger u i)) ∧
    (∀ i j, sisterTime d i j = u.clock (sisterMerger u i j)) := by
  have hh := u.divergence.trans_le u.toHybrid
  have hs := hh.trans_le u.toSide
  have ht := hs.trans_le u.toTop
  have hp (s : ℝ) (h : 0 < s) : 0 < u.clock s := by
    simpa only [u.starts] using u.increasing h
  have he := attempt_range u.stem u.toHybrid u.tail
    (u.toSide.trans (u.toTop.trans u.toTail))
  have hu := attempt_range u.upper (u.toSide.trans u.toTop) u.tail u.toTail
  have hc := attempt_range u.shared u.toTop u.tail u.toTail
  have hr := attempt_range u.lower u.toSide u.tail (u.toTop.trans u.toTail)
  have hb := attempt_range u.lower u.toSide (attempt u.shared u.tail) hc.1
  let d : Draw ι := ⟨u.rate,u.γ,u.probability,u.complement,u.clock u.tail,
    u.clock (attempt u.shared u.tail),u.clock (attempt u.upper u.tail),
    u.clock (attempt u.lower u.tail),u.clock (attempt u.stem u.tail),
    hp _ (ht.trans_le u.toTail),hp _ (hs.trans_le hc.1),hp _ (hh.trans_le hu.1),
    hp _ (hh.trans_le hr.1),hp _ (u.divergence.trans_le he.1)⟩
  have hc' : outgroupTime d true = u.clock (attempt u.shared u.tail) :=
    min_eq_left (u.increasing.monotone hc.2)
  have ht' : u.hybrid ≤ u.tail := u.toSide.trans (u.toTop.trans u.toTail)
  have hE := attempt_min u.stem _ u.increasing
  have hR := attempt_min u.lower _ u.increasing _ _ hc.1 hc.2
  refine ⟨d,rfl,rfl,?_,?_⟩
  · intro i
    cases i
    · rfl
    · exact hc'
  intro i j
  cases i <;> cases j <;> simp only [sisterTime,sisterMerger,↓reduceIte,
    Bool.false_eq_true,Bool.true_eq_false,hc']
  · rw [hE _ _ hu.1 hu.2]
    exact congrArg (min d.early) (min_eq_left (u.increasing.monotone hu.2))
  · exact (hE _ _ ht' le_rfl).symm
  · exact (hE _ _ ht' le_rfl).symm
  · rw [hE _ _ hb.1 (hb.2.trans hc.2),hR]

theorem path_law (u : PathSample ι) :
    ∃ d : Draw ι, d.rate.π = u.rate.π ∧ sisterSite d = pathSister u ∧
      crossSite d = pathCross u := by
  obtain ⟨d,hr,hp,hb,ha⟩ := path_draw u
  refine ⟨d,by rw [hr],?_,?_⟩
  · simp only [sisterSite,pathSister,hr,hp,ha]
  · simp only [crossSite,pathCross,hr,hp,hb]

theorem population_law (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    ∃ f : Ω → Draw ι, SiteIntegrable μ f ∧ marginal μ f = pathMarginal μ u ∧
      sisters μ f = pathSites μ u ∧ outgroup μ f = pathOutside μ u := by
  choose f hp h₁ h₂ using fun ω => path_law (u ω)
  refine ⟨f,site_integrable μ f ?_ ?_,?_,?_,?_⟩
  · simpa only [h₁] using ha
  · simpa only [h₂] using hb
  · funext i
    simp only [marginal,pathMarginal,hp]
  · simp only [sisters,pathSites,h₁]
  · simp only [outgroup,pathOutside,h₂]

theorem population_marginal (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    (∑ i, pathMarginal μ u i = 1) ∧ (∀ i, 0 < pathMarginal μ u i) ∧
    (∀ i, ∑ j, pathSites μ u i j = pathMarginal μ u i ∧
      ∑ j, pathOutside μ u i j = pathMarginal μ u i) := by
  obtain ⟨f,h,hp,hA,hB⟩ := population_law μ u ha hb
  rw [← hp,← hA,← hB]
  exact ⟨network_total μ f h,positive_marginal μ f h,network_rows μ f h⟩

theorem population_triangle [Nontrivial ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → PathSample ι)
    (ha : ∀ i j, AEMeasurable (fun ω => pathSister (u ω) i j) μ)
    (hb : ∀ i j, AEMeasurable (fun ω => pathCross (u ω) i j) μ) :
    0 < logDet (pathMarginal μ u) (pathSites μ u) ∧
    logDet (pathMarginal μ u) (pathSites μ u) <
      2 * logDet (pathMarginal μ u) (pathOutside μ u) ∧
    0 < normalizedSister (pathMarginal μ u) (pathSites μ u) (pathOutside μ u) ∧
    normalizedSister (pathMarginal μ u) (pathSites μ u) (pathOutside μ u) < 1 / 2 := by
  obtain ⟨f,h,hp,hA,hB⟩ := population_law μ u ha hb
  rw [← hp,← hA,← hB]
  obtain ⟨ha',hb'⟩ := network_distances μ f h
  exact ⟨ha',hb',normalized_triangle_strict μ f h⟩

end

end LogDetBound
