import ProjectiveCollapse.Carriers
noncomputable section

open ProjectiveCollapse MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapseChallenge

theorem history_topology (p : Fin 6) (j : Fin 3) :
    (geneHistory p j).quartet = pairTopology p := by
  exact ProjectiveCollapse.history_topology p j

theorem abc_topology (p : Fin 3) : pairTopology (abcPair p) = p := by
  exact ProjectiveCollapse.abc_topology p

theorem early_ab_topology (j : Fin 3) : (geneHistory 0 j).quartet = 0 := by
  exact ProjectiveCollapse.early_ab_topology j

theorem early_cd_topology (j : Fin 3) : (geneHistory 5 j).quartet = 0 := by
  exact ProjectiveCollapse.early_cd_topology j

theorem root_score_equal (q : Fin 3) (h : Weight) :
    rootScore q h = rootScore 0 h := by
  exact ProjectiveCollapse.root_score_equal q h

theorem abc_average_equal (q : Fin 3) (v : ℝ≥0∞) :
    abcAverage q v = (1/3 : ℝ≥0∞) * v := by
  exact ProjectiveCollapse.abc_average_equal q v

theorem background_equal (t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarBackground t q h = caterpillarBackground t 0 h := by
  exact ProjectiveCollapse.background_equal t q h

theorem caterpillar_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    caterpillarScore s t 0 h = caterpillarScore s t q h + caterpillarEarly s t h := by
  exact ProjectiveCollapse.caterpillar_decomposition s t q hq h

theorem balanced_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    balancedScore s t 0 h = balancedScore s t q h + balancedEarly s t h := by
  exact ProjectiveCollapse.balanced_decomposition s t q hq h

theorem caterpillar_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarScore s t q h ≤ caterpillarScore s t 0 h := by
  exact ProjectiveCollapse.caterpillar_dominance s t q h

theorem balanced_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    balancedScore s t q h ≤ balancedScore s t 0 h := by
  exact ProjectiveCollapse.balanced_dominance s t q h

theorem exp_interval_positive (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.expMeasure r (Ioo a b) := by
  exact ProjectiveCollapse.exp_interval_positive r a b hr ha hab

theorem survival_positive (r t : ℝ) : 0 < survival r t := by
  exact ProjectiveCollapse.survival_positive r t

theorem root_witness_positive (K : ℝ) (hK : 0 ≤ K) (η : ℝ≥0∞) (hη : 0 < η) :
    0 < rootWitness K η := by
  exact ProjectiveCollapse.root_witness_positive K hK η hη

theorem root_continuation_lower (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η ≤ rootContinuation r h := by
  exact ProjectiveCollapse.root_continuation_lower r K hr hK η h hh

theorem initial_root_lower (s : ℝ) (hs : 0 ≤ s) (K : ℝ) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η * ProbabilityTheory.expMeasure 1 (Ioo 0 s) ≤
      initialAvg s (fun u => rootContinuation (s-u) h) := by
  exact ProjectiveCollapse.initial_root_lower s hs K hK η h hh

theorem balanced_early_positive (s t : ℝ) (hs : 0 < s) (h : Weight)
    (hh : tailPositive h) : 0 < balancedEarly s t h := by
  exact ProjectiveCollapse.balanced_early_positive s t hs h hh

theorem caterpillar_early_positive (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (h : Weight) (hh : tailPositive h) : 0 < caterpillarEarly s t h := by
  exact ProjectiveCollapse.caterpillar_early_positive s t hs ht h hh

theorem threshold_tail_positive (τ : ℝ) : tailPositive (thresholdWeight τ) := by
  exact ProjectiveCollapse.threshold_tail_positive τ

theorem poisson_tail_positive (λ : ℝ) (hλ : 0 < λ) : tailPositive (poissonWeight λ) := by
  exact ProjectiveCollapse.poisson_tail_positive λ hλ

theorem balanced_strict (s t : ℝ) (hs : 0 < s) (q : Fin 3) (hq : q ≠ 0)
    (h : Weight) (hh : tailPositive h) (hfinite : balancedScore s t q h ≠ ∞) :
    balancedScore s t q h < balancedScore s t 0 h := by
  exact ProjectiveCollapse.balanced_strict s t hs q hq h hh hfinite

theorem caterpillar_strict (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : tailPositive h)
    (hfinite : caterpillarScore s t q h ≠ ∞) :
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  exact ProjectiveCollapse.caterpillar_strict s t hs ht q hq h hh hfinite

theorem path_exponential (λ : ℝ) (ls : List ℝ) :
    pathUnresolved (collapseProbability λ) ls = collapseProbability λ ls.sum := by
  exact ProjectiveCollapse.path_exponential λ ls

theorem collapse_probability_bounds (λ l : ℝ) (hλ : 0 ≤ λ) (hl : 0 ≤ l) :
    0 < collapseProbability λ l ∧ collapseProbability λ l ≤ 1 := by
  exact ProjectiveCollapse.collapse_probability_bounds λ l hλ hl

theorem poisson_path_retention (λ : ℝ) (ls : List ℝ) :
    1 - pathUnresolved (collapseProbability λ) ls = 1 - Real.exp (-λ * ls.sum) := by
  exact ProjectiveCollapse.poisson_path_retention λ ls

theorem subdivision_iff (c : ℝ → ℝ) : subdivisionCompatible c ↔
    c 0 = 1 ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c (x+y) = c x * c y := by
  exact ProjectiveCollapse.subdivision_iff c

theorem threshold_not_subdivision :
    ¬ subdivisionCompatible (fun x : ℝ => if x < 1 then 1 else 0) := by
  exact ProjectiveCollapse.threshold_not_subdivision fun x

theorem profile_maximum {Q : Type*} [Fintype Q] [DecidableEq Q]
    (w : Q → Fin 3 → ℝ) (target candidate : Q → Fin 3)
    (h : ∀ q k, k ≠ target q → w q k < w q (target q))
    (hne : candidate ≠ target) :
    ∑ q, w q (candidate q) < ∑ q, w q (target q) := by
  exact ProjectiveCollapse.profile_maximum w target candidate h hne

theorem exp_set_integral_bound (r : ℝ) (hr : 0 < r) (s : Set ℝ)
    (hs : MeasurableSet s) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ s, f x ≤ B) :
    (∫⁻ x in s, f x ∂ProbabilityTheory.expMeasure r) ≤ B := by
  exact ProjectiveCollapse.exp_set_integral_bound r hr s hs f B hf

theorem avg_bound (r : ℝ) (hr : 0 < r) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x, f x ≤ B) : avg r f ≤ B := by
  exact ProjectiveCollapse.avg_bound r hr f B hf

theorem initial_bound (t : ℝ) (f : Weight) (B : ℝ≥0∞)
    (hf : ∀ x ∈ Ioo 0 t, f x ≤ B) : initialAvg t f ≤ B := by
  exact ProjectiveCollapse.initial_bound t f B hf

theorem survival_le_one (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : survival r t ≤ 1 := by
  exact ProjectiveCollapse.survival_le_one r t hr ht

theorem root_choice_bound (j : Fin 3) (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootChoice j r h ≤ 1 := by
  exact ProjectiveCollapse.root_choice_bound j r h hh

theorem root_continuation_bound (r : ℝ) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootContinuation r h ≤ 1 := by
  exact ProjectiveCollapse.root_continuation_bound r h hh

theorem root_score_bound (q : Fin 3) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    rootScore q h ≤ 1 := by
  exact ProjectiveCollapse.root_score_bound q h hh

theorem after_first_bound (t r : ℝ) (ht : 0 ≤ t) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    afterFirst t r h ≤ 2 := by
  exact ProjectiveCollapse.after_first_bound t r ht h hh

theorem background_bound (t : ℝ) (ht : 0 ≤ t) (q : Fin 3)
    (h : Weight) (hh : ∀ l, h l ≤ 1) : caterpillarBackground t q h ≤ 3 := by
  exact ProjectiveCollapse.background_bound t ht q h hh

theorem balanced_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    balancedScore s t q h ≠ ∞ := by
  exact ProjectiveCollapse.balanced_wrong_finite s t hs ht q hq h hh

theorem caterpillar_wrong_finite (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : ∀ l, h l ≤ 1) :
    caterpillarScore s t q h ≠ ∞ := by
  exact ProjectiveCollapse.caterpillar_wrong_finite s t hs ht q hq h hh

theorem threshold_bounded (τ l : ℝ) : thresholdWeight τ l ≤ 1 := by
  exact ProjectiveCollapse.threshold_bounded τ l

theorem poisson_bounded (λ l : ℝ) : poissonWeight λ l ≤ 1 := by
  exact ProjectiveCollapse.poisson_bounded λ l

theorem strict_quartet_signal (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hb : ∀ l, h l ≤ 1) (hp : tailPositive h) :
    balancedScore s t q h < balancedScore s t 0 h ∧
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  exact ProjectiveCollapse.strict_quartet_signal s t hs ht q hq h hb hp

theorem threshold_signal (s t τ : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (thresholdWeight τ) < balancedScore s t 0 (thresholdWeight τ) ∧
    caterpillarScore s t q (thresholdWeight τ) < caterpillarScore s t 0 (thresholdWeight τ) := by
  exact ProjectiveCollapse.threshold_signal s t τ hs ht q hq

theorem poisson_signal (s t λ : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hλ : 0 < λ)
    (q : Fin 3) (hq : q ≠ 0) :
    balancedScore s t q (poissonWeight λ) < balancedScore s t 0 (poissonWeight λ) ∧
    caterpillarScore s t q (poissonWeight λ) < caterpillarScore s t 0 (poissonWeight λ) := by
  exact ProjectiveCollapse.poisson_signal s t λ hs ht hλ q hq

theorem carrier_count_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalCount = t.focalCount := by
  exact ProjectiveCollapse.carrier_count_rename p t

theorem carrier_set_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalSet = t.focalSet.image p := by
  exact ProjectiveCollapse.carrier_set_rename p t

theorem carrier_cluster_rename (p : Equiv.Perm (Fin 4))
    (t : CarrierTree) (s : Finset (Fin 4)) :
    (t.rename p).cluster (s.image p) ↔ t.cluster s := by
  exact ProjectiveCollapse.carrier_cluster_rename p t s

theorem carrier_displays_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree)
    (a b c d : Fin 4) :
    (t.rename p).displays (p a) (p b) (p c) (p d) ↔ t.displays a b c d := by
  exact ProjectiveCollapse.carrier_displays_rename p t a b c d

theorem carrier_inner_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).innerEdges = t.innerEdges := by
  exact ProjectiveCollapse.carrier_inner_rename p t

theorem carrier_path_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).pathEdges = t.pathEdges := by
  exact ProjectiveCollapse.carrier_path_rename p t

theorem carrier_swap_bc (t : CarrierTree) :
    (t.rename carrierSwapBC).displays 0 2 1 3 ↔ t.displays 0 1 2 3 := by
  exact ProjectiveCollapse.carrier_swap_bc t

theorem carrier_swap_ac (t : CarrierTree) :
    (t.rename carrierSwapAC).displays 2 1 0 3 ↔ t.displays 0 1 2 3 := by
  exact ProjectiveCollapse.carrier_swap_ac t

theorem carrier_singleton_no_inner (t : CarrierTree) (h : t.focalCount ≤ 1) :
    t.innerEdges = [] := by
  exact ProjectiveCollapse.carrier_singleton_no_inner t h

theorem carrier_count_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).focalCount = t.focalCount := by
  exact ProjectiveCollapse.carrier_count_inflate decoration hd t

theorem carrier_inner_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).innerEdges = t.innerEdges := by
  exact ProjectiveCollapse.carrier_inner_inflate decoration hd t

theorem carrier_path_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1)
    (t : CarrierTree) (ht : t.focalCount = 4) :
    (t.inflate decoration).pathEdges = t.pathEdges := by
  exact ProjectiveCollapse.carrier_path_inflate decoration hd t ht

theorem carrier_count_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).focalCount = t.focalCount := by
  exact ProjectiveCollapse.carrier_count_change_outer f t

theorem carrier_inner_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).innerEdges = t.innerEdges := by
  exact ProjectiveCollapse.carrier_inner_change_outer f t

theorem carrier_path_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).pathEdges = t.pathEdges := by
  exact ProjectiveCollapse.carrier_path_change_outer f t

theorem full_threshold_carrier_invariant (τ : ℝ)
    (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    fullThresholdWeight τ (t.rename p).pathEdges = fullThresholdWeight τ t.pathEdges := by
  exact ProjectiveCollapse.full_threshold_carrier_invariant τ p t

theorem full_threshold_of_long_edge (τ l : ℝ) (ls : List ℝ)
    (hl : l ∈ ls) (hτ : τ ≤ l) : fullThresholdWeight τ ls = 1 := by
  exact ProjectiveCollapse.full_threshold_of_long_edge τ l ls hl hτ

end ProjectiveCollapseChallenge
