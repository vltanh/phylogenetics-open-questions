module
public import GhostSurvival.Statements

public section
namespace GhostSurvival
open Finset MeasureTheory
open scoped ENNReal

theorem native_determinant_vanishes {X : Type} (M : PureRoot X) (p q : Pair X)
    (s t : ℝ) (hs : M.root ≤ s) (ht : M.root ≤ t) :
    crossProduct M.native p q s t = 0 :=
  GhostSurvivalProof.native_determinant_vanishes M p q s t hs ht

theorem onset_preserved {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) :
    observedSurvival G p t < 1 ↔ G.base.onset p < t :=
  GhostSurvivalProof.onset_preserved G p t

theorem ghost_determinant {X : Type} [DecidableEq X] (G : GhostModel X)
    (p q : Pair X) (hp : G.recipient ∉ p.1) (hq : G.recipient ∈ q.1)
    (s t : ℝ) (hs : G.base.root ≤ s) (hst : s < t) (ht : t ≤ G.donorAge) :
    crossProduct (observedSurvival G) p q s t =
      G.base.native p G.base.root * G.inheritance *
        (G.base.ancestral s - G.base.ancestral t) ∧
    0 < crossProduct (observedSurvival G) p q s t :=
  GhostSurvivalProof.ghost_determinant G p q hp hq s t hs hst ht

theorem recipient_by_conditional_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (p : Pair X) (t : ℝ) (ht : G.base.root < t) (unadmixed : ∃ q : Pair X, G.recipient ∉ q.1) :
    (G.recipient ∈ p.1 ↔
      ∃ q, rootNormalized (observedSurvival G) G.base.root q t <
        rootNormalized (observedSurvival G) G.base.root p t) ∧
    (∃ q, rootNormalized (observedSurvival G) G.base.root q t = G.base.ancestral t) ∧
    ∀ q, G.base.ancestral t ≤ rootNormalized (observedSurvival G) G.base.root q t :=
  GhostSurvivalProof.recipient_by_conditional_survival G p t ht unadmixed

theorem donor_age_ratio_plateau {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (rootPair : G.base.onset q = G.base.root) :
    StrictMonoOn (profileRatio G q) (Set.Icc G.base.root G.donorAge) ∧
      ∀ t ≥ G.donorAge, profileRatio G q t = profileRatio G q G.donorAge :=
  GhostSurvivalProof.donor_age_ratio_plateau G q hq rootPair

theorem inheritance_from_pre_donor_survival {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) (rootPair : G.base.onset q = G.base.root)
    (t : ℝ) (ht : G.base.root < t) (hghost : t ≤ G.donorAge) :
    (observedSurvival G q t - G.base.ancestral t) / (1 - G.base.ancestral t) =
      G.inheritance :=
  GhostSurvivalProof.inheritance_from_pre_donor_survival G q hq rootPair t ht hghost

theorem calibrated_empirical_survival {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ) (hm : 0 < m)
    (delta cap h : ℝ) (u : ℕ) (nonnegative : 0 ≤ h)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (lip : ∀ p s t, |truth p s - truth p t| ≤ cap * |s - t|)
    (empirical : ∀ p t, |dateSurvival dates p t - truth p t| ≤ delta) :
    ∀ p t, |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m :=
  GhostSurvivalProof.calibrated_empirical_survival dates reported truth hm delta cap h u nonnegative bound lip empirical

theorem postroot_order_statistic {X : Type} {m : ℕ}
    (reported dates : Pair X → Fin m → ℝ) (p : Pair X)
    (root cutoff error : ℝ) (u : ℕ)
    (rank : RankDate (reported p) u cutoff)
    (calibrated : outlierCount dates reported error p ≤ u)
    (onset : ∀ i, root ≤ dates p i) :
    root ≤ cutoff + error :=
  GhostSurvivalProof.postroot_order_statistic reported dates p root cutoff error u rank calibrated onset

theorem determinant_with_estimation_error {X : Type}
    (truth estimate : Pair X → ℝ → ℝ) (e : ℝ) (p q : Pair X) (s t : ℝ)
    (truthRange : boundedSurvival truth) (estimateRange : boundedSurvival estimate)
    (uniformError : ∀ r v, |estimate r v - truth r v| ≤ e) :
    |crossProduct estimate p q s t - crossProduct truth p q s t| ≤ 4 * e :=
  GhostSurvivalProof.determinant_with_estimation_error truth estimate e p q s t truthRange estimateRange uniformError

theorem full_plateau {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1) :
    StrictMonoOn (profileRatio G q) (Set.Icc G.base.root G.donorAge) ∧
      ∀ t ≥ G.donorAge, profileRatio G q t = profileRatio G q G.donorAge :=
  GhostSurvivalProof.full_plateau G q hq

theorem centered_inheritance {X : Type} [DecidableEq X] (G : GhostModel X)
    (q : Pair X) (hq : G.recipient ∈ q.1)
    (t : ℝ) (ht : G.base.root < t) (hghost : t ≤ G.donorAge) :
    (observedSurvival G q t - observedSurvival G q G.base.root * G.base.ancestral t) /
      (1 - G.base.ancestral t) = G.inheritance :=
  GhostSurvivalProof.centered_inheritance G q hq t ht hghost

theorem exact_identification {X : Type} [DecidableEq X] [Fintype X] (size : 3 ≤ Fintype.card X)
    (G H : GhostModel X) (hg : rootAttained G.base) (hh : rootAttained H.base)
    (same : observedSurvival G = observedSurvival H) :
    G.base.onset = H.base.onset ∧ G.base.root = H.base.root ∧
    G.recipient = H.recipient ∧ G.donorAge = H.donorAge ∧ G.inheritance = H.inheritance ∧
    G.base.native = H.base.native ∧
    ∀ t ≥ G.base.root, G.base.ancestral t = H.base.ancestral t :=
  GhostSurvivalProof.exact_identification size G H hg hh same

theorem mixed_onsets {X : Type} [DecidableEq X] (A : BasalMixture X)
    (p : Pair X) (t : ℝ) : mixedSurvival A p t < 1 ↔ A.base.onset p < t :=
  GhostSurvivalProof.mixed_onsets A p t

theorem centered_profile {X : Type} [DecidableEq X] (A : BasalMixture X)
    (p : Pair X) (hp : A.recipient ∈ p.val) (t : ℝ) (ht : A.base.root ≤ t) :
    mixedSurvival A p t / A.base.ancestral t - mixedSurvival A p A.base.root =
      ∑ g ∈ A.ages, A.mass g * transformed A.base (min t g) :=
  GhostSurvivalProof.centered_profile A p hp t ht

theorem mixed_normalized {X : Type} [DecidableEq X] (A : BasalMixture X) (p : Pair X)
    (t : ℝ) (ht : A.base.root < t) :
    A.base.ancestral t ≤ rootNormalized (mixedSurvival A) A.base.root p t ∧
    (A.recipient ∈ p.val ↔
        A.base.ancestral t < rootNormalized (mixedSurvival A) A.base.root p t) :=
  GhostSurvivalProof.mixed_normalized A p t ht

theorem finite_profile_injective {X : Type} (M : PureRoot X) (S : Finset ℝ)
    (weights : ℝ → ℝ) (old : ∀ g ∈ S, M.root < g)
    (zero : ∀ t ≥ M.root, ∑ g ∈ S, weights g * transformed M (min t g) = 0) :
    ∀ g ∈ S, weights g = 0 :=
  GhostSurvivalProof.finite_profile_injective M S weights old zero

theorem mixture_identifiable {X : Type} [DecidableEq X] [Fintype X]
    (size : 3 ≤ Fintype.card X) (A B : BasalMixture X)
    (ha : rootAttained A.base) (hb : rootAttained B.base)
    (same : mixedSurvival A = mixedSurvival B) :
    A.base.onset = B.base.onset ∧ A.base.root = B.base.root ∧
    A.recipient = B.recipient ∧ A.mass = B.mass ∧
    A.base.native = B.base.native ∧
    ∀ t ≥ A.base.root, A.base.ancestral t = B.base.ancestral t :=
  GhostSurvivalProof.mixture_identifiable size A B ha hb same

theorem pure_excluded {X : Type} [DecidableEq X] [Fintype X] (size : 3 ≤ Fintype.card X)
    (A : BasalMixture X) (M : PureRoot X) (root : rootAttained M) :
    mixedSurvival A ≠ M.native :=
  GhostSurvivalProof.pure_excluded size A M root

theorem shift_calibration {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ)
    (delta cap h : ℝ) (u : ℕ)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (modulus : ∀ p t, |truth p (t+h) - truth p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - truth p t| ≤ delta) :
    ∀ p t, |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m :=
  GhostSurvivalProof.shift_calibration dates reported truth delta cap h u bound modulus empirical

theorem cutoff_after_root {X : Type} {m : ℕ}
    (dates reported : Pair X → Fin m → ℝ) (root s h : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, root ≤ dates p i) : root ≤ s :=
  GhostSurvivalProof.cutoff_after_root dates reported root s h u clock bound spans

theorem cutoff_survival {X : Type} {m : ℕ} (hm : 0 < m)
    (reported : Pair X → Fin m → ℝ) (truth : Pair X → ℝ → ℝ)
    (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (cont : ∀ p, Continuous (truth p))
    (modulus : ∀ p t, |truth p (t+h) - truth p t| ≤ cap*h)
    (uniformError : ∀ p t,
      |dateSurvival reported p t - truth p t| ≤ errorAllowance delta cap h u m) :
    ∃ p, 1 - (errorAllowance delta cap h u m + cap*h + (u:ℝ)/m) ≤ truth p s :=
  GhostSurvivalProof.cutoff_survival hm reported truth delta cap h s u clock cont modulus uniformError

theorem unique_cutoff {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (size : 3 ≤ Fintype.card X) (reported : Pair X → Fin m → ℝ) (h : ℝ) (u : ℕ) (hu : u < m) :
    ∃! s, Cutoff reported u h s :=
  GhostSurvivalProof.unique_cutoff size reported h u hu

theorem finite_scan {X : Type} {m : ℕ} (reported : Pair X → Fin m → ℝ) (s e : ℝ) :
    Rejects reported s e ↔
      ∃ p q t, s ≤ t ∧ (t = s ∨ (∃ i, t = reported p i) ∨ ∃ i, t = reported q i) ∧
        4*e < |crossProduct (dateSurvival reported) p q s t| :=
  GhostSurvivalProof.finite_scan reported s e

theorem calibrated_size {X : Type} {m : ℕ} (M : PureRoot X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, M.root ≤ dates p i)
    (modulus : ∀ p t, |M.native p (t+h) - M.native p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - M.native p t| ≤ delta) :
    ¬ Rejects reported s (errorAllowance delta cap h u m) :=
  GhostSurvivalProof.calibrated_size M dates reported delta cap h s u clock bound spans modulus empirical

theorem mixture_power {X : Type} [DecidableEq X] {m : ℕ} (hm : 0 < m) (A : BasalMixture X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, A.base.root ≤ dates p i)
    (cont : ∀ p, Continuous (mixedSurvival A p))
    (modulus : ∀ p t, |mixedSurvival A p (t+h) - mixedSurvival A p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - mixedSurvival A p t| ≤ delta)
    (p q : Pair X) (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (t : ℝ) (ht : A.base.root ≤ t)
    (signal : let e := errorAllowance delta cap h u m
              8*e + A.base.native p A.base.root * A.total * ((e + cap*h + (u:ℝ)/m)/(1-A.total)) <
                crossProduct (mixedSurvival A) p q A.base.root t) :
    Rejects reported s (errorAllowance delta cap h u m) :=
  GhostSurvivalProof.mixture_power hm A dates reported delta cap h s u clock bound spans cont modulus empirical p q hp hq t ht signal

theorem one_donor_power {X : Type} [DecidableEq X] {m : ℕ} (hm : 0 < m) (G : GhostModel X)
    (dates reported : Pair X → Fin m → ℝ) (delta cap h s : ℝ) (u : ℕ)
    (clock : Cutoff reported u h s)
    (bound : ∀ p, outlierCount dates reported h p ≤ u)
    (spans : ∃ p, ∀ i, G.base.root ≤ dates p i)
    (cont : ∀ p, Continuous (observedSurvival G p))
    (modulus : ∀ p t, |observedSurvival G p (t+h) - observedSurvival G p t| ≤ cap*h)
    (empirical : ∀ p t, |dateSurvival dates p t - observedSurvival G p t| ≤ delta)
    (p q : Pair X) (hp : G.recipient ∉ p.val) (hq : G.recipient ∈ q.val)
    (signal : let e := errorAllowance delta cap h u m
              8*e < G.base.native p G.base.root * G.inheritance *
                (1 - G.base.ancestral G.donorAge - (e + cap*h + (u:ℝ)/m)/(1-G.inheritance))) :
    Rejects reported s (errorAllowance delta cap h u m) :=
  GhostSurvivalProof.one_donor_power hm G dates reported delta cap h s u clock bound spans cont modulus empirical p q hp hq signal

theorem false_positive_bound {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {m : ℕ} (μ : Measure Ω) (M : PureRoot X)
    (dates reported : Ω → Pair X → Fin m → ℝ) (cut : Ω → ℝ)
    (δ cap h : ℝ) (u : ℕ) (β : ℝ≥0∞) (clock : ∀ ω, Cutoff (reported ω) u h (cut ω))
    (modulus : ∀ p t, |M.native p (t+h) - M.native p t| ≤ cap*h)
    (calibration : μ {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, M.root ≤ dates ω p i)} ≤ β)
    (dkw : ∀ p, μ {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - M.native p t| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2))) :
    μ {ω | Rejects (reported ω) (cut ω) (errorAllowance δ cap h u m)} ≤
      β + (Fintype.card (Pair X) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)) :=
  GhostSurvivalProof.false_positive_bound μ M dates reported cut δ cap h u β clock modulus calibration dkw

theorem false_negative_bound {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {m : ℕ} (μ : Measure Ω) (hm : 0 < m) (A : BasalMixture X)
    (dates reported : Ω → Pair X → Fin m → ℝ) (cut : Ω → ℝ)
    (δ cap h : ℝ) (u : ℕ) (β : ℝ≥0∞) (clock : ∀ ω, Cutoff (reported ω) u h (cut ω))
    (cont : ∀ p, Continuous (mixedSurvival A p))
    (modulus : ∀ p t, |mixedSurvival A p (t+h) - mixedSurvival A p t| ≤ cap*h)
    (calibration : μ {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, A.base.root ≤ dates ω p i)} ≤ β)
    (dkw : ∀ p, μ {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - mixedSurvival A p t| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)))
    (p q : Pair X) (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (t : ℝ) (ht : A.base.root ≤ t)
    (signal : let e := errorAllowance δ cap h u m
              8*e + A.base.native p A.base.root * A.total * ((e + cap*h + (u:ℝ)/m)/(1-A.total)) <
                crossProduct (mixedSurvival A) p q A.base.root t) :
    μ {ω | ¬ Rejects (reported ω) (cut ω) (errorAllowance δ cap h u m)} ≤
      β + (Fintype.card (Pair X) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)) :=
  GhostSurvivalProof.false_negative_bound μ hm A dates reported cut δ cap h u β clock cont modulus calibration dkw p q hp hq t ht signal

open Filter Topology Set

theorem profile_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ → ℝ)
    (b t : ℝ) (old : ∀ᵐ g ∂μ, b < g) (meas : Measurable x)
    (inc : StrictMonoOn x (Ici b)) (ht : b ≤ t) :
    Tendsto (fun s => ((∫ g, x (min s g) ∂μ) - (∫ g, x (min t g) ∂μ)) / (x s - x t))
      (𝓝[>] t) (𝓝 (μ.real (Ioi t))) := by
  exact GhostSurvivalProof.profile_tail μ x b t old meas inc ht

theorem general_profile_injective (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : ℝ → ℝ) (b : ℝ) (old : ∀ᵐ g ∂μ, b < g) (old' : ∀ᵐ g ∂ν, b < g)
    (meas : Measurable x) (inc : StrictMonoOn x (Ici b))
    (eq : ∀ t ≥ b, (∫ g, x (min t g) ∂μ) = ∫ g, x (min t g) ∂ν) :
    μ = ν := by
  exact GhostSurvivalProof.general_profile_injective μ ν x b old old' meas inc eq

theorem profile_secant (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ → ℝ)
    (b t s : ℝ) (old : ∀ᵐ g ∂μ, b < g) (meas : Measurable x)
    (inc : StrictMonoOn x (Ici b)) (ht : b ≤ t) (hs : t < s)
    (y z η : ℝ) (hy : |y - ∫ g, x (min t g) ∂μ| ≤ η)
    (hz : |z - ∫ g, x (min s g) ∂μ| ≤ η) :
    μ.real (Ioi s) - 2*η/(x s-x t) ≤ (z-y)/(x s-x t) ∧
    (z-y)/(x s-x t) ≤ μ.real (Ioi t) + 2*η/(x s-x t) := by
  exact GhostSurvivalProof.profile_secant μ x b t s old meas inc ht hs y z η hy hz

end GhostSurvival
