module

public import CalibratedGap.Main

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace CalibratedGapChallenge
open CalibratedGap
open Finset
open scoped Classical

theorem reference_shift {U : Type} [Fintype U] (s : U) (C : Finset U)
    (hC : C.Nonempty) (v : Score U) :
    gap C hC (relative s v) = gap C hC v := by
  exact CalibratedGap.reference_shift s C hC v

theorem nonnegativeGap {U : Type} [Fintype U] (C : Finset U) (h : C.Nonempty) (v : Score U) :
    0 ≤ gap C h v := by
  exact CalibratedGap.nonnegativeGap C h v

theorem histogram_convolution {U : Type} [Fintype U] [DecidableEq U]
    (previous step : List (Score U)) (z : Score U) :
    histogram (previous.flatMap fun v => step.map fun w => v + w) z =
      ∑ w ∈ step.toFinset, histogram step w * histogram previous (z - w) := by
  exact CalibratedGap.histogram_convolution previous step z

theorem tableSize {U : Type} (banks : List (List (Score U))) :
    (totalRows banks).length = (banks.map List.length).prod := by
  exact CalibratedGap.tableSize banks

theorem tableWeight {U : Type} [Fintype U] [DecidableEq U] (banks : List (List (Score U)))
    (C : Finset U) (h : C.Nonempty) (d : ℤ) :
    weightAt banks C h d = ((totalRows banks).map (gap C h)).count d := by
  exact CalibratedGap.tableWeight banks C h d

theorem jointLaw {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
    (p : ∀ i, β i → ℝ) (hp : ∀ i, Law (p i)) : Law (joint p) := by
  exact CalibratedGap.jointLaw p hp

theorem compareProduct {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
    (p q : ∀ i, β i → ℝ) (A : (∀ i, β i) → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i x, 0 ≤ q i x)
    (h : ∀ i (y : Rest β i), (∑ x, p i x * A (join i x y)) ≤ ∑ x, q i x * A (join i x y)) :
    (∑ x, joint p x * A x) ≤ ∑ x, joint q x * A x := by
  exact CalibratedGap.compareProduct p q A hp hq h

theorem bitProduct {R : ℕ}
    (p : ℝ) (i j : Fin R) :
    (∑ w : Fin R → Bool, toss p w * (hit (w i)*hit (w j))) =
      p^2 + (if i = j then p*(1-p) else 0) := by
  exact CalibratedGap.bitProduct p i j

theorem indicatorCovariance {Ω : Type} [Fintype Ω] {R : ℕ}
    (μ p : Ω → ℝ) (hnorm : ∑ w, μ w = 1)
    (i j : Fin R) (h : i ≠ j) :
    (∑ v : Ω × (Fin R → Bool), action μ p v * (hit (v.2 i)*hit (v.2 j))) -
      (∑ v : Ω × (Fin R → Bool), action μ p v * hit (v.2 i)) *
      (∑ v : Ω × (Fin R → Bool), action μ p v * hit (v.2 j)) = variance μ p := by
  exact CalibratedGap.indicatorCovariance μ p hnorm i j h

theorem bank_reuse_variance {Ω : Type} [Fintype Ω] {R : ℕ}
    (hR : 0 < R) (μ p : Ω → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hnorm : ∑ w, μ w = 1) (hp : ∀ w, p w ∈ Set.Icc (0 : ℝ) 1) :
    let outcomes := Ω × (Fin R → Bool)
    let joint : outcomes → ℝ := fun pair => μ pair.1 *
      ∏ i : Fin R, if pair.2 i then p pair.1 else 1 - p pair.1
    let fraction : outcomes → ℝ := fun pair =>
      (∑ i : Fin R, if pair.2 i then 1 else 0) / (R : ℝ)
    variance joint fraction =
      (∑ w, μ w * p w * (1 - p w)) / (R : ℝ) + variance μ p := by
  exact CalibratedGap.bank_reuse_variance hR μ p hμ hnorm hp

theorem pointMassLimit {Ω : Type} [Fintype Ω]
    [DecidableEq Ω] (reject : Ω → ℝ) (α : ℝ)
    (h : ∀ x, (∑ y, spike x y * reject y) ≤ α) (w : Ω) :
    reject w ≤ α := by
  exact CalibratedGap.pointMassLimit reject α h w

theorem composite_null_level {Ω : Type} [Fintype Ω] (μ T bound : Ω → ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (hnorm : ∑ w, μ w = 1)
    (hbound : ∀ w, tail μ T (T w) ≤ bound w)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w, if bound w ≤ α then μ w else 0) ≤ α := by
  exact CalibratedGap.composite_null_level μ T bound hμ hnorm hbound α hα

theorem allocatedLevel {Ω : Type} [Fintype Ω]
    {I : Type} [Fintype I] (μ : Ω → ℝ) (hμ : Law μ)
    (p : I → Ω → ℝ) (a : I → ℝ) (α : ℝ) (ha : ∑ i, a i ≤ α)
    (h : ∀ i, (∑ w, if p i w ≤ a i then μ w else 0) ≤ a i) :
    eventMass μ (fun w => ∃ i, p i w ≤ a i) ≤ α := by
  exact CalibratedGap.allocatedLevel μ hμ p a α ha h

theorem exchangeableLevel {Ω : Type} [Fintype Ω] {M : ℕ}
    (μ : (Fin (M+1) → Ω) → ℝ)
    (hμ : Law μ) (T : Ω → ℝ)
    (hs : ∀ w i, μ (w ∘ Equiv.swap 0 i) = μ w)
    (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (∑ w, if scoreRank T w 0 ≤ α then μ w else 0) ≤ α := by
  exact CalibratedGap.exchangeableLevel μ hμ T hs α hα

theorem reportTail {Ω G : Type} [Fintype Ω] [Fintype G]
    (μ : Ω → ℝ) (R : Ω → G → ℝ) (Y : G → ℝ) (hμ : Law μ)
    (hR : ∀ w, Law (R w)) {t c : ℝ} (hc : c < t) :
    tail μ (report R Y) t ≤ stopLoss (marginal μ R) Y c / (t-c) := by
  exact CalibratedGap.reportTail μ R Y hμ hR hc

theorem calibratedReport {Ω G : Type} [Fintype Ω] [Fintype G]
    (μ : Ω → ℝ) (R : Ω → G → ℝ) (Y : G → ℝ) (hμ : Law μ)
    (hR : ∀ w, Law (R w)) (p : Ω → ℝ)
    (hp : ∀ w, 1 ≤ p w ∨ ∃ c < report R Y w,
      stopLoss (marginal μ R) Y c ≤ p w * (report R Y w-c))
    (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (∑ w, if p w ≤ α then μ w else 0) ≤ α := by
  exact CalibratedGap.calibratedReport μ R Y hμ hR p hp α hα

theorem sharpTail {G : Type} [Fintype G]
    (Q Y : G → ℝ) (hQ : Law Q) (t : ℝ) :
    ∃ (μ : Bool → ℝ) (R : Bool → G → ℝ),
      Law μ ∧ (∀ w, Law (R w)) ∧ marginal μ R = Q ∧
      (tail μ (report R Y) t = 1 ∨
        ∃ k, Y k < t ∧ tail μ (report R Y) t = stopLoss Q Y (Y k) / (t-Y k)) := by
  exact CalibratedGap.sharpTail Q Y hQ t

theorem posteriorMarginal {Ω : Type} [Fintype Ω]
    {G D : Type} [Fintype D]
    (p : D → ℝ) (M : D → G → ℝ) (A : D → Ω → ℝ) (R : Ω → G → ℝ)
    (hpost : ∀ d g, p d * marginal (A d) R g = M d g) :
    marginal (marginal p A) R = fun g => ∑ d, M d g := by
  exact CalibratedGap.posteriorMarginal p M A R hpost

theorem robustReport {Ω G : Type} [Fintype Ω] [Fintype G]
    (p q : Ω → ℝ) (h : Ω → G → ℝ) (Y : G → ℝ)
    (hh : ∀ w, Law (h w)) (c κ H : ℝ)
    (hH : ∀ g, max (Y g - c) 0 ≤ H) :
    stopLoss (marginal p h) Y c ≤ κ * stopLoss (marginal q h) Y c +
      discrepancy p q κ * H := by
  exact CalibratedGap.robustReport p q h Y hh c κ H hH

theorem kernelMixture {Ω G : Type} [Fintype Ω] [Fintype G]
    {H : Type} (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → H → ℝ) :
    marginal (marginal q A) P = marginal q (fun g => marginal (A g) P) := by
  exact CalibratedGap.kernelMixture q A P

theorem kernelStationary {Ω G : Type} [Fintype Ω] [Fintype G]
    (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hA : ∀ g, Law (A g))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w) :
    marginal q (fun g => marginal (A g) P) = q := by
  exact CalibratedGap.kernelStationary q A P hA h

theorem prescribed_kingman_path (ell r : ℕ) (h : 1 ≤ ell) (t : ℝ) (ht : 0 ≤ t) :
    mergerMass ell r t = ∑ j ∈ Finset.Icc ell (ell + r),
      (Real.exp (-t)) ^ kingmanRate j /
        ∏ h ∈ (Finset.Icc ell (ell + r)).erase j,
          ((kingmanRate h : ℝ) - kingmanRate j) := by
  exact CalibratedGap.prescribed_kingman_path ell r h t ht

theorem historyLaw {d : ℕ}
    {H : Type} (hs : Finset H) (root : H → ℚ)
    (ell r : H → Fin d → ℕ) (h : ∀ u ∈ hs, ∀ j, 1 ≤ ell u j)
    (t : Fin d → ℝ) (ht : ∀ j, 0 ≤ t j) :
    historyPolynomial hs root ell r (fun j => Real.exp (-t j)) =
      ∑ u ∈ hs, (root u : ℝ) * ∏ j, mergerMass (ell u j) (r u j) (t j) := by
  exact CalibratedGap.historyLaw hs root ell r h t ht

theorem historyBound {d : ℕ}
    {H : Type} (hs : Finset H) (root : H → ℚ)
    (ell r : H → Fin d → ℕ) (m : Fin d → ℕ)
    (h : ∀ u ∈ hs, ∀ j, ell u j + r u j ≤ m j) :
    DegreeBound (fun j => kingmanRate (m j)) (historyPolynomial hs root ell r) := by
  exact CalibratedGap.historyBound hs root ell r m h

theorem rewardBound {d : ℕ}
    {L : ℕ} {G : Type} [Fintype G]
    (q : Fin L → G → (Fin d → ℝ) → ℝ)
    (D : Fin L → Fin d → ℕ) (h : ∀ i g, DegreeBound (D i) (q i g))
    (W : (Fin L → G) → ℚ) :
    DegreeBound (∑ i, D i) (fun x => ∑ g, (W g : ℝ) * ∏ i, q i (g i) x) := by
  exact CalibratedGap.rewardBound q D h W

theorem reportBound {d : ℕ}
    {L : ℕ} {G B : Type} [Fintype G] [Fintype B]
    (q : Fin L → G → (Fin d → ℝ) → ℝ)
    (D : Fin L → Fin d → ℕ) (h : ∀ i g, DegreeBound (D i) (q i g))
    (K : Fin L → G → B → ℚ) (T : (Fin L → B) → ℝ) (a : ℝ) :
    DegreeBound (∑ i, D i) (fun x => ∑ w : Fin L → B, if a ≤ T w then
      ∏ i, ∑ g, (K i g (w i) : ℝ) * q i g x else 0) := by
  exact CalibratedGap.reportBound q D h K T a

theorem finite_channel_tail_polynomial {L d : ℕ} {G B : Type}
    [Fintype G] [Fintype B] (q : G → Coeff d) (K : Fin L → G → B → ℚ)
    (T : (Fin L → B) → ℝ) (a : ℝ) :
    ∃ P : Coeff d, ∀ x : Fin d → ℝ,
      eval P x = ∑ w : Fin L → B, if a ≤ T w then
        ∏ i : Fin L, ∑ g : G, (K i g (w i) : ℝ) * eval (q g) x else 0 := by
  exact CalibratedGap.finite_channel_tail_polynomial q K T a

theorem polyDiff {d : ℕ}
    (P : Coeff d) {x y : Fin d → ℝ} (hx : Cube x) (hy : Cube y)
    {δ : ℝ} (h : ∀ j, |x j - y j| ≤ δ) : |eval P x - eval P y| ≤ modulus P * δ := by
  exact CalibratedGap.polyDiff P hx hy h

theorem grid_upper_bound {d k : ℕ} (hk : 0 < k) (P : Coeff d)
    (x : Fin d → ℝ) (hx : Cube x) (M : ℝ)
    (hM : ∀ g : Fin d → Fin (k + 1),
      eval P (fun j => ((g j).val : ℝ) / (k : ℝ)) ≤ M) :
    eval P x ≤ M + modulus P / (2 * (k : ℝ)) := by
  exact CalibratedGap.grid_upper_bound hk P x hx M hM

theorem gridSandwich {d : ℕ}
    {S : Type} [Fintype S] [Nonempty S]
    {k : ℕ} (hk : 0 < k) (P : S → Coeff d) {ε : ℝ}
    (hε : ∀ s, modulus (P s)/(2*(k:ℝ)) ≤ ε) :
    ∃ z : S × (Fin d → Fin (k+1)),
      let U := eval (P z.1) (gridPoint z.2) + modulus (P z.1)/(2*(k:ℝ))
      (∀ s x, Cube x → eval (P s) x ≤ U) ∧
      ∀ V : ℝ, (∀ s x, Cube x → eval (P s) x ≤ V) → U ≤ V + ε := by
  exact CalibratedGap.gridSandwich hk P hε

theorem gridAccuracy {d : ℕ}
    {S : Type} [Fintype S] [Nonempty S] (P : S → Coeff d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, n ≤ k → ∀ s, modulus (P s)/(2*(k:ℝ)) ≤ ε := by
  exact CalibratedGap.gridAccuracy P he

theorem priorShift {Ω G : Type} [Fintype Ω] [Fintype G]
    (p q Y : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hA : ∀ g, Law (A g)) (hP : ∀ w, Law (P w))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w)
    (c κ H : ℝ) (hH : ∀ g, max (Y g - c) 0 ≤ H) :
    stopLoss (marginal (marginal p A) P) Y c ≤ κ * stopLoss q Y c +
      discrepancy p q κ * H := by
  exact CalibratedGap.priorShift p q Y A P hA hP h c κ H hH

theorem discrepancyGrid {G : Type} [Fintype G]
    {d k : ℕ} (hk : 0 < k) (P : G → Coeff d)
    (x : Fin d → ℝ) (hx : Cube x) (q : G → ℝ) (κ M : ℝ)
    (hM : ∀ g : Fin d → Fin (k+1), discrepancy (fun i => eval (P i) (gridPoint g)) q κ ≤ M) :
    discrepancy (fun i => eval (P i) x) q κ ≤ M + (∑ i, modulus (P i))/(2*(k:ℝ)) := by
  exact CalibratedGap.discrepancyGrid hk P x hx q κ M hM

theorem mismatch_gap {L : ℕ} (draw : Fin L → Fin 3) :
    gap ({0} : Finset (Fin 3)) (by simp) (mismatchLoss draw) = tripleGap draw := by
  exact CalibratedGap.mismatch_gap draw

theorem triple_monotone {L : ℕ}
    (before after : Fin L → Row) (h : ∀ i, towardNull (before i) (after i))
    (F : ℤ → ℝ) (hf : Monotone F) :
    (∑ draw, resampling after draw * F (tripleGap draw)) ≤
      ∑ draw, resampling before draw * F (tripleGap draw) := by
  exact CalibratedGap.triple_monotone before after h F hf

theorem triple_mean_monotone {L : ℕ} (before after : Fin L → Row)
    (h : ∀ i, towardNull (before i) (after i))
    (hpositive : ∀ i, 0 < ∑ j, before i j) :
    meanGap after ≤ meanGap before := by
  exact CalibratedGap.triple_mean_monotone before after h hpositive

theorem meanEvidence {L : ℕ}
    : MonotoneEvidence (L := L) meanGap := by
  exact CalibratedGap.meanEvidence

theorem tailEvidence {L : ℕ}
    (d : ℤ) :
    MonotoneEvidence (L := L) (gapUpper d) := by
  exact CalibratedGap.tailEvidence d

theorem uniformOrbit (b : Row) (f : ℕ → ℝ)
    (hf : ConditionalBankLaw b f) (v : ↥(orbit b)) :
    (∑ i, f (v.val i)) / 3 = uniform ↥(orbit b) v := by
  exact CalibratedGap.uniformOrbit b f hf v

theorem tiltLaw (b : Row) (x : ℝ) (f : ℕ → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ConditionalBankLaw b f) : Law (rowTilt b x f) := by
  exact CalibratedGap.tiltLaw b x f hx hf

theorem oneTilt (b : Row) (x : ℝ) (f : ℕ → ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hf : ConditionalBankLaw b f) (A : ↥(orbit b) → ℝ)
    (ha : ∀ v w, towardNull v.val w.val → A w ≤ A v) :
    (∑ v, rowTilt b x f v * A v) ≤ ∑ v, uniform ↥(orbit b) v * A v := by
  exact CalibratedGap.oneTilt b x f hx hf A ha

theorem tiltComparison {L : ℕ}
    (b : Fin L → Row)
    (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i)) (A : Ref b → ℝ)
    (hA : ∀ y z, (∀ i, towardNull (refBanks y i) (refBanks z i)) → A z ≤ A y) :
    Law (nullLaw (b := b) x f) ∧
    (∑ w : Ref b, nullLaw x f w * A w) ≤ ∑ w : Ref b, uniform (Ref b) w * A w := by
  exact CalibratedGap.tiltComparison b x f hx hf A hA

theorem orbit_tilt_tail {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T) (a : ℝ) :
    (∑ w : Ref b, if a ≤ T (refBanks w) then nullLaw x f w else 0) ≤
      (∑ w : Ref b, if a ≤ T (refBanks w) then 1 else 0) /
        (Fintype.card (Ref b) : ℝ) := by
  exact CalibratedGap.orbit_tilt_tail b x f hx hf T hT a

theorem exact_permutation_level {L : ℕ} (b : Fin L → Row) (x : Fin L → ℝ)
    (f : Fin L → ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : Ref b, if referenceP T w ≤ α then nullLaw x f w else 0) ≤ α := by
  exact CalibratedGap.exact_permutation_level b x f hx hf T hT α hα

theorem monte_carlo_permutation_level {L M : ℕ} (b : Fin L → Row)
    (hM : 0 < M) (x : Fin L → ℝ) (f : Fin L → ℕ → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ i, ConditionalBankLaw (b i) (f i))
    (T : (Fin L → Row) → ℝ) (hT : MonotoneEvidence T)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∑ rep : Fin M → Ref b,
       ∑ w : Ref b, if monteCarloP T w rep ≤ α then nullLaw x f w else 0) /
        (Fintype.card (Fin M → Ref b) : ℝ) ≤ α := by
  exact CalibratedGap.monte_carlo_permutation_level b hM x f hx hf T hT α hα

theorem singletonReference {L : ℕ}
    (w : Fin L → Fin 3) :
    referenceP meanGap (b := singletonRows w)
      (fun i => ⟨singletonRows w i, mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩⟩) = singletonP w := by
  exact CalibratedGap.singletonReference w

theorem maximalMass {L : ℕ}
    (hL : 0 < L) (p : Fin 3 → ℝ) :
    tail (joint (fun _ : Fin L => p)) (fun w => (tripleGap w : ℝ)) L =
      p 1 ^ L + p 2 ^ L := by
  exact CalibratedGap.maximalMass hL p

theorem antiReporter (x : ℝ) (hx : x < 1)
    (p : Fin 3 → ℝ) (hp : ∀ j, p j = (1 - species 0 (1-x) j)/2) :
    2/27 < tail (joint (fun _ : Fin 3 => p)) (fun w => (tripleGap w : ℝ)) 3 := by
  exact CalibratedGap.antiReporter x hx p hp

theorem falseSingleton (x : ℝ) :
    tail (joint (fun _ : Fin 1 => species 0 (1-x))) (fun w => (tripleGap w : ℝ)) 1 =
      2*x/3 := by
  exact CalibratedGap.falseSingleton x

theorem antiSize (x : ℝ) (hx : x < 1)
    (p : Fin 3 → ℝ) (hp : ∀ j, p j = (1 - species 0 (1-x) j)/2) (h : Law p) :
    2/27 < (∑ w : Fin 3 → Fin 3, if singletonP w ≤ 2/27 then joint (fun _ => p) w else 0) := by
  exact CalibratedGap.antiSize x hx p hp h

theorem retention {Ω G : Type} [Fintype Ω] [Fintype G]
    (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hq : Law q) (hA : ∀ g, Law (A g))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w)
    (g : G) (hg : 0 < q g) : q g ≤ marginal (A g) P g := by
  exact CalibratedGap.retention q A P hq hA h g hg

theorem tripleRetain {Ω : Type} [Fintype Ω]
    (A : Fin 3 → Ω → ℝ) (P : Ω → Fin 3 → ℝ)
    (hA : ∀ j, Law (A j)) (hP : ∀ w, Law (P w))
    (h : ∀ w j, marginal (uniform (Fin 3)) A w * P w j = uniform (Fin 3) j * A j w)
    (δ : ℝ) (hd : δ ∈ Set.Icc (0:ℝ) 1) :
    let K := fun j => marginal (A j) P
    let p := marginal (species 0 δ) K
    1/3 ≤ p 0 ∧ (K 0 1 = K 0 2 → p 1 ≤ 1/3 ∧ p 2 ≤ 1/3) := by
  exact CalibratedGap.tripleRetain A P hA hP h δ hd

theorem starComparison {L : ℕ}
    (p : Fin L → Fin 3 → ℝ) (hp : ∀ i, Law (p i))
    (h : ∀ i, p i 1 ≤ 1/3 ∧ p i 2 ≤ 1/3)
    (F : ℤ → ℝ) (hf : Monotone F) :
    average (joint p) (fun w => F (tripleGap w)) ≤
      average (uniform (Fin L → Fin 3)) (fun w => F (tripleGap w)) := by
  exact CalibratedGap.starComparison p hp h F hf

theorem mismatchComparison {L : ℕ}
    (p : Fin L → Fin 3 → ℝ) (hp : ∀ i, Law (p i))
    (h : ∀ i, 1/3 ≤ p i 0) (F : ℤ → ℝ) (hf : Monotone F) :
    average (joint p) (fun w => F (tripleGap w)) ≤
      average (uniform (Fin L → Fin 3)) (fun w => F (mismatchLoss w 0)) := by
  exact CalibratedGap.mismatchComparison p hp h F hf

theorem finiteMgf {G : Type} [Fintype G]
    (p X : G → ℝ) (hp : Law p) (hx : ∀ i, |X i| ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    (∑ i, p i * Real.exp (s * X i)) ≤ Real.exp (s * average p X + s^2/2) := by
  exact CalibratedGap.finiteMgf p X hp hx s hs

theorem finiteHoeffding {G : Type} [Fintype G]
    {L : ℕ} (p X : Fin L → G → ℝ) (hp : ∀ i, Law (p i))
    (hx : ∀ i j, |X i j| ≤ 1) (a : ℝ) (ha : 0 ≤ a) :
    tail (joint p) (aggregate X) ((∑ i, average (p i) (X i)) + L * a) ≤
      Real.exp (-(L:ℝ) * a^2 / 2) := by
  exact CalibratedGap.finiteHoeffding p X hp hx a ha

theorem starGap {L : ℕ}
    (a : ℝ) (h : 0 < (L:ℝ) * a) (ha : 0 ≤ a) :
    tail (uniform (Fin L → Fin 3)) (fun w => (tripleGap w : ℝ)) (L*a) ≤
      2 * Real.exp (-(L:ℝ) * a^2 / 2) := by
  exact CalibratedGap.starGap a h ha

theorem singletonPower {L : ℕ}
    (j : Fin 3) (hj : j ≠ 0) (p : Fin L → Fin 3 → ℝ)
    (hp : ∀ i, Law (p i)) (a : ℝ) (ha : 0 ≤ a)
    (h : 0 < L*a) (hm : 2 * (L:ℝ) * a ≤ ∑ i, average (p i) (advantage j)) :
    (∑ w, if 2 * Real.exp (-(L:ℝ) * a^2 / 2) < singletonP w then joint p w else 0) ≤
      Real.exp (-(L:ℝ) * a^2 / 2) := by
  exact CalibratedGap.singletonPower j hj p hp a ha h hm

theorem speciesPower {L : ℕ}
    (hL : 0 < L) (j : Fin 3) (hj : j ≠ 0) (δ : ℝ)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) :
    (∑ w : Fin L → Fin 3, if 2 * Real.exp (-(L:ℝ) * δ^2 / 8) < singletonP w then
       joint (fun _ => species j δ) w else 0) ≤ Real.exp (-(L:ℝ) * δ^2 / 8) := by
  exact CalibratedGap.speciesPower hL j hj δ hδ

end CalibratedGapChallenge
