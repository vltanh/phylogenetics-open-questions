import CriticalHeight.Defs
import CriticalHeight.TensorDefs
import CriticalHeight.DiscreteDefs

noncomputable section
open scoped Classical
namespace CriticalHeightChallenge
open CriticalHeight

variable {Ω : Type*} [Fintype Ω]

/- Independent problem statements: intentional obligations only below. -/

theorem finite_chebyshev (p : Law Ω) (X : Ω → ℝ) (m r : ℝ) (hr : 0 < r) :
    mass p (fun ω => r ≤ |X ω - m|) ≤ moment2 p X m / r ^ 2 := by
  sorry

theorem finite_mixture_event_bound {Η Ξ : Type*} [Fintype Η] [Fintype Ξ]
    (p : Law Η) (q : Η → Law Ξ) (good : Η → Prop)
    (A : Η → Ξ → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    mixtureMass p q A ≤ mass p (fun h => ¬ good h) + b := by
  sorry

theorem homology_sandwich {α : Type*} [DecidableEq α]
    (S : Finset α) (position left right : α → ℝ) (s e H : ℝ)
    (Fa Fb : ℝ → ℝ)
    (haBefore : ∀ x ∈ S, ∀ j, position x ≤ j → left x ≤ Fa j)
    (haAfter : ∀ x ∈ S, ∀ j, j < position x → Fa j < left x)
    (hbBefore : ∀ x ∈ S, ∀ j, position x ≤ j → right x ≤ Fb j)
    (hbAfter : ∀ x ∈ S, ∀ j, j < position x → Fb j < right x)
    (ha1 : |Fa (s - H) - (s - H)| ≤ H)
    (ha2 : |Fa (s + H) - (s + H)| ≤ H)
    (ha3 : |Fa (e - H) - (e - H)| ≤ H)
    (ha4 : |Fa (e + H) - (e + H)| ≤ H)
    (hb2 : |Fb (s + H) - (s + H)| ≤ H)
    (hb3 : |Fb (e - H) - (e - H)| ≤ H) :
    innerSites S position s e H ⊆ jointBlock S left right s e ∧
    jointBlock S left right s e ⊆ outerSites S position s e H := by
  sorry

theorem homology_card_sandwich {α : Type*} [DecidableEq α]
    (I S O : Finset α) (hIS : I ⊆ S) (hSO : S ⊆ O) :
    (I.card : ℝ) ≤ S.card ∧ (S.card : ℝ) ≤ O.card := by
  sorry

theorem survival_deviation {Ni S No L H R p : ℝ}
    (hlo : Ni ≤ S) (hhi : S ≤ No) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hH : 0 ≤ H)
    (hNi : |Ni - (L - 2 * H) * p| ≤ R)
    (hNo : |No - (L + 2 * H) * p| ≤ R) :
    |S - L * p| ≤ 2 * H + R := by
  sorry

theorem enlarged_intervals_disjoint {s t L H x : ℝ}
    (hgap : s + 2 * L ≤ t) (hH : 2 * H < L)
    (hleft : x ≤ s + L + H) : ¬ t - H < x := by
  sorry

theorem generator_first (ι z : ℝ) : criticalGenerator ι (fun x => x) z = ι := by
  sorry

theorem generator_second (ι z : ℝ) :
    criticalGenerator ι (fun x => x ^ 2) z = 2 * (1 + ι) * z + ι := by
  sorry

theorem prefix_variance_bound (j A ι B L D : ℝ)
    (hj : 0 ≤ j) (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hjmax : j ≤ 3 * B * L) (hAD : A ≤ D) (hD : 1 ≤ D)
    (hDBL : D ≤ B * L) :
    prefixVariance j A ι ≤ 8 * B * L * D := by
  sorry

theorem root_prefix_variance_bound (A ι B L D : ℝ)
    (hA : 0 ≤ A) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1)
    (hAD : A ≤ D) (hD : 1 ≤ D) (hDBL : D ≤ B * L) :
    prefixVariance (8 * B * L) A ι ≤ 18 * B * L * D := by
  sorry

theorem block_product_variance (p : Law Ω) (X Y : Ω → ℝ) (C L : ℝ)
    (hX : mean p (fun ω => X ω ^ 4) ≤ C * L ^ 2)
    (hY : mean p (fun ω => Y ω ^ 4) ≤ C * L ^ 2) :
    variance p (fun ω => X ω * Y ω) ≤ C * L ^ 2 := by
  sorry

theorem centered_sum_moment {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0) :
    moment2 p (fun ω => ∑ j, X j ω) (∑ j, m j) =
      ∑ j, moment2 p (X j) (m j) := by
  sorry

theorem average_moment_bound {J : Type*} [Fintype J]
    (p : Law Ω) (X : J → Ω → ℝ) (m : J → ℝ) (B L C : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hcard : (Fintype.card J : ℝ) = B)
    (hc : ∀ i j, i ≠ j →
      mean p (fun ω => (X i ω - m i) * (X j ω - m j)) = 0)
    (hv : ∀ j, moment2 p (X j) (m j) ≤ C * L ^ 2) :
    moment2 p (fun ω => (∑ j, X j ω) / (B * L))
      ((∑ j, m j) / (B * L)) ≤ C / B := by
  sorry

theorem fourth_moment_recurrence (m κ : ℝ) :
    m * κ + 3 * m * (m - 1) + 6 * m + κ =
      (m + 1) * κ + 3 * (m + 1) * m := by
  sorry

theorem fourth_moment_bound (L κ C : ℝ) (hL : 1 ≤ L)
    (hκ : κ ≤ C) (hC : 3 ≤ C) :
    L * κ + 3 * L * (L - 1) ≤ C * L ^ 2 := by
  sorry

theorem average_bias {J : Type*} [Fintype J] (S : J → ℝ)
    (B L p q r : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hcard : (Fintype.card J : ℝ) = B)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hS : ∀ i, |S i - L * p| ≤ r) :
    |(∑ i, q * S i) / (B * L) - p * q| ≤ r / L := by
  sorry

theorem root_tail {Ω V : Type*} [Fintype Ω] [Fintype V]
    (p : Law Ω) (Z : V → Ω → ℝ) (m : V → ℝ)
    (n B L D : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hm : ∀ v, 8 * B * L ≤ m v)
    (hv : ∀ v, moment2 p (Z v) (m v) ≤ 18 * B * L * D) :
    mass p (fun ω => ∃ v, Z v ω < 4 * B * L) ≤ 3 * n * D / (B * L) := by
  sorry

theorem endpoint_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m target : E → ℝ)
    (n B L D H : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H)
    (hcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hbias : ∀ e, |m e - target e| ≤ D)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ 8 * B * L * D) :
    mass p (fun ω => ∃ e, H < |X e ω - target e|)
      ≤ 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by
  sorry

theorem survival_tail {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : Law Ω) (X : E → Ω → ℝ) (m : E → ℝ)
    (n B L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R)
    (hcard : (Fintype.card E : ℝ) ≤ 2 * n ^ 2 * B)
    (hv : ∀ e, moment2 p (X e) (m e) ≤ L / 2) :
    mass p (fun ω => ∃ e, R < |X e ω - m e|) ≤ n ^ 2 * B * L / R ^ 2 := by
  sorry

theorem finite_reconstruction_certificate
    {Η Ξ V E W P : Type*}
    [Fintype Η] [Fintype Ξ] [Fintype V] [Fintype E] [Fintype W] [Fintype P]
    (p : Law Η) (q : Η → Law Ξ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (X : Η → P → Ξ → ℝ) (xm : Η → P → ℝ) (truth : P → ℝ)
    (n B L D H R C s : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, moment2 p (Z v) (zm v) ≤ 18 * B * L * D)
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, moment2 p (F e) (fm e) ≤ 8 * B * L * D)
    (hnv : ∀ w, moment2 p (N w) (nm w) ≤ L / 2)
    (hxm : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, |xm h j - truth j| ≤ bias L H R)
    (hxv : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, moment2 (q h) (X h j) (xm h j) ≤ C / B) :
    mixtureMass p q (fun h ω =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ finiteRisk n B L D H R C s := by
  sorry

theorem four_term_budget (n B L D H R C s δ : ℝ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H) (hR : 0 < R) (hs : 0 < s)
    (h0 : 12 * n * D ≤ δ * B * L)
    (h1 : 2048 * n ^ 2 * B ^ 2 * L * D ≤ δ * H ^ 2)
    (h2 : 4 * n ^ 2 * B * L ≤ δ * R ^ 2)
    (h3 : 4 * C * n ^ 2 ≤ δ * B * s ^ 2) :
    finiteRisk n B L D H R C s ≤ δ := by
  sorry

theorem floor_radius (ε L : ℝ) (hsize : 32 ≤ ε * L) :
    ε * L / 32 ≤ (⌊ε * L / 16⌋ : ℤ) ∧
    ((⌊ε * L / 16⌋ : ℤ) : ℝ) ≤ ε * L / 16 := by
  sorry

theorem bias_budget (ε L H R : ℝ) (hL : 0 < L)
    (hH : H ≤ ε * L / 16) (hR : R = ε * L / 8) :
    bias L H R + ε / 2 ≤ 3 * ε / 4 := by
  sorry

theorem design_budget (n B L D H C ε δ : ℝ)
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hD : 1 ≤ D) (hC : 3 ≤ C)
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hBlo : 16 * C * n ^ 2 ≤ δ * ε ^ 2 * B)
    (hLlo : 2097152 * n ^ 2 * B ^ 2 * D ≤ δ * ε ^ 2 * L)
    (hHlo : ε * L / 32 ≤ H) (hHhi : H ≤ ε * L / 16) :
    finiteRisk n B L D H (ε * L / 8) C (ε / 2) ≤ δ := by
  sorry

theorem clip_error (x t ε : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hε : 0 ≤ ε) (h : |x - t| ≤ ε) : |clipUnit x - t| ≤ ε := by
  sorry

theorem absolute_to_relative (x y A r : ℝ) (hA : 0 < A)
    (hr0 : 0 < r) (hr1 : r < 1)
    (herr : |x - y| ≤ A * (1 - r) / 2) (hmax : A < max x y) :
    0 < x ∧ 0 < y ∧ r * x < y ∧ r * y < x := by
  sorry

theorem log_distance_distortion (d y M τ : ℝ) (hτ : 0 < τ)
    (herr : |Real.exp (-d) - y| ≤
      Real.exp (-(M + τ)) * (1 - Real.exp (-τ)) / 2)
    (hshort : d < M + τ ∨ (0 < y ∧ -Real.log y < M + τ)) :
    0 < y ∧ |-Real.log y - d| < τ := by
  sorry

theorem mean_map {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (f : Ω → Ξ) (g : Ξ → ℝ) :
    mean (Law.map p f) g = mean p (fun x => g (f x)) := by
  sorry

theorem mean_tensor_product {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) :
    mean (Law.tensor p) (fun z => ∏ i, f i (z i)) = ∏ i, mean (p i) (f i) := by
  sorry

theorem tensor_centered_cross_zero {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (m : I → ℝ)
    (hm : ∀ i, mean (p i) (f i) = m i) (i j : I) (hij : i ≠ j) :
    mean (Law.tensor p) (fun z => (f i (z i) - m i) * (f j (z j) - m j)) = 0 := by
  sorry

theorem markov_pair_cross_moment {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb : ℝ)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hsecond : mean π (fun a => w a ^ 2) = 1) :
    mean (markovPairLaw π left right) (fun z => pairLeft w z * pairRight w z) = qa * qb := by
  sorry

theorem independent_block_moments {Ω : Type*} [Fintype Ω]
    (site : Bool → Law Ω) (left right : Ω → ℝ) (κ q : ℝ)
    (hl0 : ∀ b, mean (site b) left = 0)
    (hr0 : ∀ b, mean (site b) right = 0)
    (hl2 : ∀ b, mean (site b) (fun x => left x ^ 2) = 1)
    (hr2 : ∀ b, mean (site b) (fun x => right x ^ 2) = 1)
    (hl4 : ∀ b, mean (site b) (fun x => left x ^ 4) = κ)
    (hr4 : ∀ b, mean (site b) (fun x => right x ^ 4) = κ)
    (hlr : ∀ b, mean (site b) (fun x => left x * right x) = if b then q else 0)
    (paired : List Bool) :
    mean (blockLaw site paired) (blockSum left paired.length) = 0 ∧
    mean (blockLaw site paired) (blockSum right paired.length) = 0 ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 2) = paired.length ∧
    mean (blockLaw site paired) (fun x => blockSum left paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x => blockSum right paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw site paired) (fun x =>
      blockSum left paired.length x * blockSum right paired.length x) = q * sharedCount paired := by
  sorry

theorem markov_block_moments {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ) (paired : List Bool) :
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairLeft w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired) (blockSum (pairRight w) paired.length) = 0 ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 2) = paired.length ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairLeft w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired)
      (fun x => blockSum (pairRight w) paired.length x ^ 4) =
      (paired.length : ℝ) * κ + 3 * paired.length * (paired.length - 1 : ℝ) ∧
    mean (blockLaw (siteLaw π left right) paired) (fun x =>
      blockSum (pairLeft w) paired.length x * blockSum (pairRight w) paired.length x) =
        (qa * qb) * sharedCount paired := by
  sorry

theorem retained_estimator_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedLaw π left right paired) (retainedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedLaw π left right paired) (retainedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  sorry

theorem retained_observed_moments {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 (retainedObservedLaw π left right paired) (retainedObservedEstimate w paired B L)
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  sorry

theorem projected_retained_moments {Ω α I : Type*}
    [Fintype Ω] [Fintype α] [Fintype I]
    (state : Law Ω) (π : Law α) (left right : α → Law α)
    (w : α → ℝ) (qa qb κ C B L : ℝ)
    (hstationaryA : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (hstationaryB : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (paired : I → List Bool) (hlen : ∀ i, ((paired i).length : ℝ) = L)
    (read : Ω → ∀ i, TensorSpace (α × α) (paired i).length)
    (hprojection : Law.map state read = retainedObservedLaw π left right paired)
    (hB : 0 < B) (hcard : (Fintype.card I : ℝ) = B)
    (hL : 1 ≤ L) (hκ : κ ≤ C) (hC : 3 ≤ C) :
    mean state (fun z => retainedObservedEstimate w paired B L (read z)) =
      retainedCenter paired (qa * qb) B L ∧
    moment2 state (fun z => retainedObservedEstimate w paired B L (read z))
      (retainedCenter paired (qa * qb) B L) ≤ C / B := by
  sorry

theorem discrete_chebyshev {Ω : Type*} (p : DiscreteLaw Ω)
    (X : Ω → ℝ) (m r V : ℝ) (hr : 0 < r)
    (hV : discreteMomentBound p X m V) :
    discreteMass p (fun ω => r ≤ |X ω - m|) ≤ V / r ^ 2 := by
  sorry

theorem discrete_mixture_event_bound {Η : Type*} {Ξ : Η → Type*}
    [∀ h, Fintype (Ξ h)] (p : DiscreteLaw Η) (q : ∀ h, Law (Ξ h))
    (good : Η → Prop) (A : ∀ h, Ξ h → Prop) (b : ℝ) (hb : 0 ≤ b)
    (hgood : ∀ h, good h → mass (q h) (A h) ≤ b) :
    discreteMixtureMass p q A ≤ discreteMass p (fun h => ¬good h) + b := by
  sorry

theorem discrete_root_tail {Ω V : Type*} [Fintype V]
    (p : DiscreteLaw Ω) (Z : V → Ω → ℝ) (m : V → ℝ)
    (n B L D : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hm : ∀ v, 8 * B * L ≤ m v)
    (hv : ∀ v, discreteMomentBound p (Z v) (m v) (18 * B * L * D)) :
    discreteMass p (fun ω => ∃ v, Z v ω < 4 * B * L) ≤ 3 * n * D / (B * L) := by
  sorry

theorem discrete_endpoint_tail {Ω E : Type*} [Fintype E]
    (p : DiscreteLaw Ω) (X : E → Ω → ℝ) (m target : E → ℝ)
    (n B L D H : ℝ) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H)
    (hcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hbias : ∀ e, |m e - target e| ≤ D)
    (hv : ∀ e, discreteMomentBound p (X e) (m e) (8 * B * L * D)) :
    discreteMass p (fun ω => ∃ e, H < |X e ω - target e|)
      ≤ 512 * n ^ 2 * B ^ 2 * L * D / H ^ 2 := by
  sorry

theorem discrete_survival_tail {Ω E : Type*} [Fintype E]
    (p : DiscreteLaw Ω) (X : E → Ω → ℝ) (m : E → ℝ)
    (n B L R : ℝ) (hL : 0 ≤ L) (hR : 0 < R)
    (hcard : (Fintype.card E : ℝ) ≤ 2 * n ^ 2 * B)
    (hv : ∀ e, discreteMomentBound p (X e) (m e) (L / 2)) :
    discreteMass p (fun ω => ∃ e, R < |X e ω - m e|) ≤ n ^ 2 * B * L / R ^ 2 := by
  sorry

theorem discrete_reconstruction_certificate
    {Η V E W P : Type*} {Ξ : Η → Type*}
    [∀ h, Fintype (Ξ h)] [Fintype V] [Fintype E] [Fintype W] [Fintype P]
    (p : DiscreteLaw Η) (q : ∀ h, Law (Ξ h))
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (X : ∀ h, P → Ξ h → ℝ) (xm : Η → P → ℝ) (truth : P → ℝ)
    (n B L D H R C s : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 0 < L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, discreteMomentBound p (Z v) (zm v) (18 * B * L * D))
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, discreteMomentBound p (F e) (fm e) (8 * B * L * D))
    (hnv : ∀ w, discreteMomentBound p (N w) (nm w) (L / 2))
    (hxm : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, |xm h j - truth j| ≤ bias L H R)
    (hxv : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      (∀ w, |N w h - nm w| ≤ R) →
      ∀ j, moment2 (q h) (X h j) (xm h j) ≤ C / B) :
    discreteMixtureMass p q (fun h ω =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s < |X h j ω - truth j|))
      ≤ finiteRisk n B L D H R C s := by
  sorry

theorem marked_reconstruction_certificate
    {Η V E W P I α : Type*} {Ξ : Η → Type*}
    [∀ h, Fintype (Ξ h)] [Fintype V] [Fintype E] [Fintype W]
    [Fintype P] [Fintype I] [Fintype α]
    (p : DiscreteLaw Η) (state : ∀ h, Law (Ξ h)) (π : Law α)
    (left right : P → α → Law α) (w : α → ℝ)
    (qa qb survival : P → ℝ)
    (Z : V → Η → ℝ) (zm : V → ℝ)
    (F : E → Η → ℝ) (fm target : E → ℝ)
    (N : W → Η → ℝ) (nm : W → ℝ)
    (inside outside : P → I → W)
    (paired : Η → P → I → List Bool)
    (read : ∀ h j, Ξ h → ∀ i, TensorSpace (α × α) (paired h j i).length)
    (n B L D H R C s κ : ℝ)
    (hn : 0 ≤ n) (hB : 0 < B) (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hH : 0 < H) (hDH : 2 * D ≤ H) (hR : 0 < R)
    (hC : 3 ≤ C) (hs : 0 < s) (hκ : κ ≤ C)
    (hVcard : (Fintype.card V : ℝ) ≤ 2 * n)
    (hEcard : (Fintype.card E : ℝ) ≤ 16 * n ^ 2 * B)
    (hWcard : (Fintype.card W : ℝ) ≤ 2 * n ^ 2 * B)
    (hPcard : (Fintype.card P : ℝ) ≤ n ^ 2)
    (hIcard : (Fintype.card I : ℝ) = B)
    (hzm : ∀ v, 8 * B * L ≤ zm v)
    (hzv : ∀ v, discreteMomentBound p (Z v) (zm v) (18 * B * L * D))
    (hfm : ∀ e, |fm e - target e| ≤ D)
    (hfv : ∀ e, discreteMomentBound p (F e) (fm e) (8 * B * L * D))
    (hnv : ∀ a, discreteMomentBound p (N a) (nm a) (L / 2))
    (hstationaryA : ∀ j b, (∑ a, π.weight a * (left j a).weight b) = π.weight b)
    (hstationaryB : ∀ j b, (∑ a, π.weight a * (right j a).weight b) = π.weight b)
    (heigenA : ∀ j a, mean (left j a) w = qa j * w a)
    (heigenB : ∀ j a, mean (right j a) w = qb j * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (hfourth : mean π (fun a => w a ^ 4) = κ)
    (hsurvival : ∀ j, 0 ≤ survival j ∧ survival j ≤ 1)
    (hcorr : ∀ j, 0 ≤ qa j * qb j ∧ qa j * qb j ≤ 1)
    (hlen : ∀ h j i, ((paired h j i).length : ℝ) = L)
    (hinside : ∀ j i, nm (inside j i) = (L - 2 * H) * survival j)
    (houtside : ∀ j i, nm (outside j i) = (L + 2 * H) * survival j)
    (hsandwich : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j i, N (inside j i) h ≤ sharedCount (paired h j i) ∧
        (sharedCount (paired h j i) : ℝ) ≤ N (outside j i) h)
    (hprojection : ∀ h,
      (∀ v, 4 * B * L ≤ Z v h) →
      (∀ e, |F e h - target e| ≤ H) →
      ∀ j, Law.map (state h) (read h j) =
        retainedObservedLaw π (left j) (right j) (paired h j)) :
    discreteMixtureMass p state (fun h z =>
      (∃ v, Z v h < 4 * B * L) ∨
      (∃ j, bias L H R + s <
        |retainedObservedEstimate w (paired h j) B L (read h j z) -
          survival j * (qa j * qb j)|)) ≤ finiteRisk n B L D H R C s := by
  sorry

end CriticalHeightChallenge
