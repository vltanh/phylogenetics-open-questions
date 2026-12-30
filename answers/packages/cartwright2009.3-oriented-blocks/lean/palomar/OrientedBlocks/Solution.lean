module

public import OrientedBlocks.Results

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OrientedBlocksChallenge
open OrientedBlocks Finset Filter
open scoped Classical Topology

theorem pulley {S : Type} [Countable S] (π : S → ℝ) (K : ℝ → S → S → ℝ)
    (hπ : (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ x y, 0 ≤ K t x y)
    (hstoch : ∀ t : ℝ, 0 ≤ t → ∀ x, Summable (K t x) ∧ (∑' y, K t x y) = 1)
    (hrev : ∀ t : ℝ, 0 ≤ t → ∀ x y, π x * K t x y = π y * K t y x)
    (hsem : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x y,
      (∑' a, K t x a * K s a y) = K (t + s) x y)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : S) :
    (∑' a, π a * K t a x * K s a y) = π x * K (t + s) x y := by
  exact OrientedBlocks.pulley π K hπ hnonneg hstoch hrev hsem ht hs x y

theorem repeat_sum {σ : Type} {em : Emissions σ} {b : Parameters} {z w : ℝ}
    [Fintype σ] (hb : valid b) (he : validEmissions em)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    HasWeight (repeatedCycles (cycleWeight b em) n) z w ((lengthKernel b z w)^n) := by
  exact OrientedBlocks.repeat_sum hb he hz hw n

theorem likelihood_prob {σ : Type} {em : Emissions σ} {b : Parameters} {count : Mass}
    [Fintype σ] (hc : probabilityMass count) (hb : valid b)
    (he : validEmissions em) : HasSum (likelihood count b em) 1 := by
  exact OrientedBlocks.likelihood_prob hc hb he

theorem length_pgf {σ : Type} [Fintype σ] (count : Mass) (hc : probabilityMass count)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    observedPgf count b em z w = lengthPgf count b z w := by
  exact OrientedBlocks.length_pgf count hc b hb em he z w hz hw

theorem recover_kernel (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (heq : sameLengthPgf count b c) : sameKernel b c := by
  exact OrientedBlocks.recover_kernel count hc hcount b c hb hc' heq

theorem identify_cycle {σ : Type} [Fintype σ] {e f : Emissions σ} {b c : Parameters} {count : Mass}
    (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (hc' : valid c) (he : validEmissions e) (hf : validEmissions f)
    (h : sameObservations count b c e f) :
    cycleWeight b e = cycleWeight c f := by
  exact OrientedBlocks.identify_cycle hc hcount hb hc' he hf h

theorem pair_mixture {σ : Type} [Fintype σ] {em : Emissions σ} {b : Parameters} {count : Mass} {m : ℕ}
    (hc : probabilityMass count) (hb : valid b) (he : validEmissions em)
    (hm : minSupport b.deletion m) (p : WordPair σ) (hx : p.1.length = m)
    (hy : p.2.length = m) :
    likelihood count b em p =
      sharedMass count b m * sharedWord em p +
      (lengthAtom count b em m m - sharedMass count b m) * independentWord em p := by
  exact OrientedBlocks.pair_mixture hc hb he hm p hx hy

theorem minimal_pair_mixture {σ : Type} [Fintype σ] [DecidableEq σ]
    (count : Mass) (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em)
    (m : ℕ) (hm : minSupport b.deletion m) (x y : σ) :
    0 < sharedMass count b m ∧
    firstLetters count b em m x y =
      sharedMass count b m * em.shared x y +
      (lengthAtom count b em m m - sharedMass count b m) * em.letter x * em.letter y := by
  exact OrientedBlocks.minimal_pair_mixture count hc hcount b hb em he m hm x y

theorem identify_letters {σ : Type} {e f : Emissions σ} {b c : Parameters}
    [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hf : validEmissions f)
    (hk : cycleWeight b e = cycleWeight c f) : e.letter = f.letter := by
  exact OrientedBlocks.identify_letters hb hc he hf hk

theorem deviation_slice {σ : Type} {m : ℕ} (b : Parameters) (e : Emissions σ) (hd : b.deletion 0 = 0)
    (hm : ∀ k < m, b.deletion k = 0) (x x' y : σ) (u v : List σ)
    (hu : u.length+1 = m) (hv : v.length+1 = m) (xs ys : List σ) (hs : xs = [] ∨ ys = []) :
    deviation e (cycleWeight b e) x x' y (u++xs) (v++ys) =
      (b.p 0*b.p 1*b.deletion m*contrast e x x' y*sharedWord e (u,v))*privatePair b e (xs,ys) := by
  exact OrientedBlocks.deviation_slice b e hd hm x x' y u v hu hv xs ys hs

theorem informative_transfer {σ : Type} {e f : Emissions σ} {b c : Parameters}
    [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hi : informative e) (hπ : e.letter = f.letter)
    (h : cycleWeight b e = cycleWeight c f) : informative f := by
  exact OrientedBlocks.informative_transfer hb hc he hi hπ h

theorem private_proportion {σ : Type} {e f : Emissions σ} {b c : Parameters} {m : ℕ}
    [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hi : informative e) (hπ : e.letter = f.letter)
    (h : cycleWeight b e = cycleWeight c f) (hm : minSupport b.deletion m)
    (hm' : ∀ k < m, c.deletion k = 0) :
    ∃ a d : ℝ, a ≠ 0 ∧ ∀ xs ys, xs = [] ∨ ys = [] →
      a * privatePair b e (xs,ys) = d * privatePair c f (xs,ys) := by
  exact OrientedBlocks.private_proportion hb hc he hi hπ h hm hm'

theorem identify_inserts {σ : Type} [Fintype σ] {e f : Emissions σ} {b c : Parameters} {m : ℕ}
    (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hf : validEmissions f)
    (hi : informative e) (hπ : e.letter = f.letter) (h : cycleWeight b e = cycleWeight c f)
    (hm : minSupport b.deletion m) (hm' : ∀ k < m, c.deletion k = 0) :
    b.u = c.u ∧ b.insertion = c.insertion := by
  exact OrientedBlocks.identify_inserts hb hc he hf hi hπ h hm hm'

theorem full_identification {σ : Type} [Fintype σ] (count : Mass)
    (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b c : Parameters) (hb : valid b) (hc' : valid c) (e f : Emissions σ)
    (he : validEmissions e) (hf : validEmissions f)
    (hi : informative e) (h : sameObservations count b c e f) :
    b = c ∧ e = f := by
  exact OrientedBlocks.full_identification count hc hcount b c hb hc' e f he hf hi h

theorem recover_fraction (b : Parameters) (t : Fin 2 → ℝ) (δ «λ» : ℝ)
    (ht : ∀ i, 0 < t i) (hδ : 0 < δ) («hλ» : 0 < «λ») (hclock : clocks b t δ «λ») :
    fraction b = t 0 / (t 0 + t 1) ∧
    ∀ i : Fin 2, Real.log (1 - b.u i) / Real.log (b.p i) = «λ» / δ := by
  exact OrientedBlocks.recover_fraction b t δ «λ» ht hδ «hλ» hclock

theorem free_clocks (b : Parameters) (hb : valid b)
    (t : Fin 2 → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ δ η : Fin 2 → ℝ, (∀ i, 0 < δ i ∧ 0 < η i) ∧ branchClocks b t δ η := by
  exact OrientedBlocks.free_clocks b hb t ht

theorem eigen_calibration {σ : Type} [Fintype σ] (e : Emissions σ) (v : σ → ℝ)
    (γ T : ℝ) (hc : ∑ x, e.letter x * v x = 0)
    (hn : ∑ x, e.letter x * v x ^ 2 = 1)
    (hs : ∀ x, ∑ y, e.shared x y * v y = e.letter x * Real.exp (-γ*T) * v x) :
    calibrated e (covarianceTest v) γ T := by
  exact OrientedBlocks.eigen_calibration e v γ T hc hn hs

theorem reset_calibration {σ : Type} [Fintype σ] (π : σ → ℝ) (hp : ∀ x, 0 < π x)
    (hs : ∑ x, π x = 1) (γ T : ℝ) (hg : 0 < γ) (ht : 0 < T) (x y : σ) (hn : x ≠ y) :
    validEmissions (resetChannel π (Real.exp (-γ*T))) ∧
    calibrated (resetChannel π (Real.exp (-γ*T))) (offDiagonal x y) γ T := by
  exact OrientedBlocks.reset_calibration π hp hs γ T hg ht x y hn

theorem calibrated_identification {σ : Type} [Fintype σ] (count : Mass)
    (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b c : Parameters) (hb : valid b) (hc' : valid c) (e f : Emissions σ)
    (he : validEmissions e) (hf : validEmissions f)
    (F : Emissions σ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (t t' : Fin 2 → ℝ) (δ η δ' η' : ℝ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i) (hδ : 0 < δ) (hη : 0 < η)
    (hδ' : 0 < δ') (hη' : 0 < η') (h : clocks b t δ η) (h' : clocks c t' δ' η')
    (hec : calibrated e F γ (totalTime t)) (hfc : calibrated f F γ (totalTime t'))
    (hobs : sameObservations count b c e f) :
    b = c ∧ e = f ∧ t = t' ∧ δ = δ' ∧ η = η' := by
  exact OrientedBlocks.calibrated_identification count hc hcount b c hb hc' e f he hf F γ hγ t t' δ η δ' η' ht ht' hδ hη hδ' hη' h h' hec hfc hobs

theorem cancel_insertion (b : Parameters) (hb : valid b)
    (z w : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    crossRatio b z w - 1 =
      odds (b.p 0) * odds (b.p 1) *
        (pgf b.deletion (z * w) - pgf b.deletion z * pgf b.deletion w) /
      ((1 + odds (b.p 0) * pgf b.deletion z) * (1 + odds (b.p 1) * pgf b.deletion w)) := by
  exact OrientedBlocks.cancel_insertion b hb z w hz hw

theorem equal_survivals (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hv : varies b.deletion) (heq : sameLengthPgf count b c) :
    b.p 0 = b.p 1 ↔ c.p 0 = c.p 1 := by
  exact OrientedBlocks.equal_survivals count hc hcount b c hb hc' hv heq

theorem shift_rigidity (f : Mass) (hf : positiveLength f) (hv : varies f)
    (s l : ℝ) (hs : 0 < s) (hl : 0 < l) (hr : relation f s l) : s = 1 := by
  exact OrientedBlocks.shift_rigidity f hf hv s l hs hl hr

theorem unequal_identification (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hv : varies b.deletion) (hne : b.p 0 ≠ b.p 1)
    (heq : sameLengthPgf count b c) : b = c := by
  exact OrientedBlocks.unequal_identification count hc hcount b c hb hc' hv hne heq

theorem unequal_branch_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (hm : ∃ m, minSupport b.deletion m ∧ nonGeometric b.deletion m)
    (hm' : ∃ m, minSupport c.deletion m ∧ nonGeometric c.deletion m)
    (hne : b.p 0 ≠ b.p 1) (hne' : c.p 0 ≠ c.p 1)
    (heq : sameLengthPgf count b c) : b = c := by
  exact OrientedBlocks.unequal_branch_identifiability count hc hcount b c hb hc' hm hm' hne hne' heq

theorem support_separated_identifiability (count : Mass) (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n) (b c : Parameters) (hb : valid b) (hc' : valid c)
    (J : ℕ) (hJ : 1 ≤ J) (hsep : separated b J) (hsep' : separated c J)
    (heq : sameLengthPgf count b c) : b = c := by
  exact OrientedBlocks.support_separated_identifiability count hc hcount b c hb hc' J hJ hsep hsep' heq

theorem phased_from_solution {σ : Type} {b : Parameters} {em : Emissions σ} {q : ℝ} {seed A : WordPair σ → ℝ}
    (hq : 0 < q ∧ q < 1) (hb : valid b)
    (h : solves q (cycleWeight b em) seed A) :
    ∃ B C, phasedWith q b em seed A B C := by
  exact OrientedBlocks.phased_from_solution hq hb h

theorem phased_unique {σ : Type} {b : Parameters} {em : Emissions σ} {q : ℝ} {seed A B C : WordPair σ → ℝ}
    {A' B' C' : WordPair σ → ℝ}
    (h : phasedWith q b em seed A B C) (h' : phasedWith q b em seed A' B' C') :
    A = A' ∧ B = B' ∧ C = C' := by
  exact OrientedBlocks.phased_unique h h'

theorem phased_forward {σ : Type} [Fintype σ] (q : ℝ) (hq : 0 < q ∧ q < 1)
    (b : Parameters) (hb : valid b) (em : Emissions σ) (he : validEmissions em) :
    ∃ A B C : WordPair σ → ℝ, phased q b em A B C ∧
      ∀ w, likelihood (geometricCount q) b em w = (1 - q) * A w := by
  exact OrientedBlocks.phased_forward q hq b hb em he

theorem directed_phases {σ : Type} {b : Parameters} {em : Emissions σ} {q : ℝ}
    [Fintype σ] (hq : 0 < q ∧ q < 1) (hb : valid b)
    (he : validEmissions em) (i : Fin 2) (ins : Bool) :
    let k := cycleWeight b em
    let r := directed b em i ins
    let seed := fun p => q*convolve (forward q k) r p
    (∃ B C, phasedWith q b em seed (forwardMarks q k r) B C) ∧
    ∀ p, (∑' n, geometricCount q n * markedCycles k r n p) =
      (1-q)*forwardMarks q k r p := by
  exact OrientedBlocks.directed_phases hq hb he i ins

theorem compact_estimation {σ Θ : Type} [Fintype σ] [TopologicalSpace Θ] [CompactSpace Θ]
    (count : Mass) (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b : Θ → Parameters) (e : Θ → Emissions σ) (hb : ∀ t, valid (b t))
    (he : ∀ t, validEmissions (e t)) (hi : ∀ t, informative (e t))
    (h : continuousData b e) (hj : ∀ s t, b s = b t → e s = e t → s = t)
    (θ : Θ) (E : ℕ → WordPair σ → ℝ) (he' : ∀ n x, 0 ≤ E n x) (hm : ∀ n, HasSum (E n) 1)
    (hE : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 (sequenceLaw count b e θ x)))
    (S : ℕ → Finset (WordPair σ)) (hS : ∀ n, (S n).Nonempty)
    (hT : ∀ x, ∀ᶠ n in atTop, x ∈ S n) :
    (∃ a, minimizes (sequenceLaw count b e) E S hS a) ∧
    ∀ a, minimizes (sequenceLaw count b e) E S hS a → Tendsto a atTop (𝓝 θ) := by
  exact OrientedBlocks.compact_estimation count hc hcount b e hb he hi h hj θ E he' hm hE S hS hT

end OrientedBlocksChallenge
