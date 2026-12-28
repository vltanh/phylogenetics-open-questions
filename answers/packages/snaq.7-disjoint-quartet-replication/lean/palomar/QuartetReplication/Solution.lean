module

public import QuartetReplication.Calibration
public import QuartetReplication.Regret

@[expose] public section
namespace QuartetReplicationChallenge
open QuartetReplication
open Finset Real
open scoped Classical

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

theorem energy_nonneg (p x : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ energy p x := by
  exact QuartetReplication.energy_nonneg p x hp

theorem weighted_square_le (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (x i) ^ 2 := by
  exact QuartetReplication.weighted_square_le w x hw

theorem weighted_gap_identity (w x : I → ℝ) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * ((∑ i, w i) * (∑ i, w i * (x i) ^ 2) - (∑ i, w i * x i) ^ 2) := by
  exact QuartetReplication.weighted_gap_identity w x

theorem weighted_square_lt (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : I) (hi : 0 < w i) (hj : 0 < w j) (hne : x i ≠ x j) :
    (∑ k, w k * x k) ^ 2 < (∑ k, w k) * ∑ k, w k * (x k) ^ 2 := by
  exact QuartetReplication.weighted_square_lt w x hw i j hi hj hne

theorem weighted_energy_le (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) :
    energy p (weightedScore w x) ≤ (totalWeight w) ^ 2 * v := by
  exact QuartetReplication.weighted_energy_le p w x v hp hw hm

theorem weighted_energy_lt (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) (ω₀ : Ω) (i j : I)
    (hp₀ : 0 < p ω₀) (hi : 0 < w i) (hj : 0 < w j)
    (hne : x i ω₀ ≠ x j ω₀) :
    energy p (weightedScore w x) < (totalWeight w) ^ 2 * v := by
  exact QuartetReplication.weighted_energy_lt p w x v hp hw hm ω₀ i j hp₀ hi hj hne

theorem weighted_mean (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ)
    (hx : ∀ i, mean p (x i) = 0) : mean p (weightedScore w x) = 0 := by
  exact QuartetReplication.weighted_mean p w x hx

theorem mixture_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) :
    energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) =
      r * (totalWeight w) ^ 2 * energy p f +
        (1 - r) * energy q (weightedScore w x) := by
  exact QuartetReplication.mixture_energy r p q w f x

theorem mixture_lower (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hq : ∀ ω, 0 ≤ q ω) :
    r * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  exact QuartetReplication.mixture_lower r p q w f x hr hq

theorem uniform_near_maximum (r ε : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hε : 1 - ε ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  exact QuartetReplication.uniform_near_maximum r ε p q w f x hr hε hp hq

theorem equal_weight_ratio (m : ℕ) (hm : 0 < m) :
    (totalWeight (fun _ : Fin m => (1 : ℝ))) ^ 2 /
      weightSquares (fun _ : Fin m => (1 : ℝ)) = m := by
  exact QuartetReplication.equal_weight_ratio m hm

theorem inflation_bounds (A W S v r : ℝ) (hv : 0 < v) (hS : 0 < S)
    (hl : r * W ^ 2 * v ≤ A) (hu : A ≤ W ^ 2 * v) :
    r * (W ^ 2 / S) ≤ A / (v * S) ∧ A / (v * S) ≤ W ^ 2 / S := by
  exact QuartetReplication.inflation_bounds A W S v r hv hS hl hu

omit finiteK finiteΩ in
theorem mixture_mass_nonneg (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    ∀ z, 0 ≤ mixtureMass r p q z := by
  exact QuartetReplication.mixture_mass_nonneg r p q hr0 hr1 hp hq

theorem mixture_mass_one (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hp : ∑ k, p k = 1) (hq : ∑ ω, q ω = 1) :
    (∑ z, mixtureMass r p q z) = 1 := by
  exact QuartetReplication.mixture_mass_one r p q hp hq

omit finiteI in
theorem mixture_coordinate_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : energy p f = v) (hx : ∀ i, energy q (x i) = v) (i : I) :
    energy (mixtureMass r p q) (mixtureScore f x i) = v := by
  exact QuartetReplication.mixture_coordinate_energy r p q f x v hp hx i

omit finiteI in
theorem mixture_coordinate_mean (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ)
    (hp : mean p f = 0) (hx : ∀ i, mean q (x i) = 0) (i : I) :
    mean (mixtureMass r p q) (mixtureScore f x i) = 0 := by
  exact QuartetReplication.mixture_coordinate_mean r p q f x hp hx i

theorem effective_replication_bound (V W v r : ℝ) (hV : 0 < V)
    (hr : 0 < r) (hbound : r * W ^ 2 * v ≤ V) :
    W ^ 2 * v / V ≤ 1 / r := by
  exact QuartetReplication.effective_replication_bound V W v r hV hr hbound

theorem kingmanMGF_closed (n : ℕ) : kingmanMGF n = 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  exact QuartetReplication.kingmanMGF_closed n

theorem kingmanMGF_lt_three (n : ℕ) : kingmanMGF n < 3 := by
  exact QuartetReplication.kingmanMGF_lt_three n

theorem kingmanMGF_nonneg (n : ℕ) : 0 ≤ kingmanMGF n := by
  exact QuartetReplication.kingmanMGF_nonneg n

theorem conditional_survival_bound (s T : ℝ) :
    min 1 (Real.exp (s - T)) ≤ Real.exp (-T) * Real.exp s := by
  exact QuartetReplication.conditional_survival_bound s T

theorem finite_stem_tail (n : ℕ) (T b : ℝ)
    (hb : b ≤ Real.exp (-T) * kingmanMGF n) : b ≤ 3 * Real.exp (-T) := by
  exact QuartetReplication.finite_stem_tail n T b hb

theorem four_stems (b : Fin 4 → ℝ) (T r : ℝ)
    (hb : ∀ i, b i ≤ 3 * Real.exp (-T)) (hr : 1 - ∑ i, b i ≤ r) :
    1 - 12 * Real.exp (-T) ≤ r := by
  exact QuartetReplication.four_stems b T r hb hr

theorem explicit_stem_length (ε : ℝ) (hε : 0 < ε) :
    12 * Real.exp (-Real.log (12 / ε)) = ε := by
  exact QuartetReplication.explicit_stem_length ε hε

theorem product_success_lower {J : Type*} (s : Finset J) (b : J → ℝ)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    1 - ∑ j ∈ s, b j ≤ ∏ j ∈ s, (1 - b j) := by
  exact QuartetReplication.product_success_lower s b hb0 hb1

theorem stemSuccess_bounds (b : Fin 4 → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb1 : ∀ i, b i ≤ 1) :
    0 ≤ stemSuccess b ∧ stemSuccess b ≤ 1 ∧ 1 - ∑ i, b i ≤ stemSuccess b := by
  exact QuartetReplication.stemSuccess_bounds b hb0 hb1

theorem four_stem_weighted_bounds (b : Fin 4 → ℝ) (n : Fin 4 → ℕ) (T : ℝ)
    (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ) (f : K → ℝ) (x : I → Ω → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hbt : ∀ i, b i ≤ Real.exp (-T) * kingmanMGF (n i))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy q (x i) = energy p f) :
    (1 - 12 * Real.exp (-T)) * (totalWeight w) ^ 2 * energy p f ≤
        energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ∧
      energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ≤
        (totalWeight w) ^ 2 * energy p f := by
  exact QuartetReplication.four_stem_weighted_bounds b n T p q w f x hb0 hb1 hbt hp hq hw hm

theorem quartet_card (m : ℕ) (j : Fin m) : (quartet m j).card = 4 := by
  exact QuartetReplication.quartet_card m j

theorem quartet_disjoint (m : ℕ) (j k : Fin m) (hjk : j ≠ k) :
    Disjoint (quartet m j) (quartet m k) := by
  exact QuartetReplication.quartet_disjoint m j k hjk

theorem prune_graft {α β : Type*} (t : BTree α) (g : α → BTree β)
    (keep : β → Bool) (select : α → β)
    (hg : ∀ a, (g a).prune keep = some (.leaf (select a))) :
    (t.graft g).prune keep = some (t.map select) := by
  exact QuartetReplication.prune_graft t g keep select hg

theorem test_mixture_error (r a b : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(r * a + (1 - r) * b) - a| ≤ 1 - r := by
  exact QuartetReplication.test_mixture_error r a b _hr0 hr1 ha0 ha1 hb0 hb1

theorem simultaneous_coupling (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : ℕ) :
    1 - (L : ℝ) * ε ≤ (1 - ε) ^ L := by
  exact QuartetReplication.simultaneous_coupling ε _hε0 hε1 L

theorem replicated_log_score (w : I → ℝ) (counts : K → ℝ) (logp : K → ℝ) :
    (∑ i, w i * ∑ k, counts k * logp k) =
      totalWeight w * ∑ k, counts k * logp k := by
  exact QuartetReplication.replicated_log_score w counts logp

theorem replicated_contrast (W l₀ l₁ : ℝ) :
    2 * (W * l₁ - W * l₀) = W * (2 * (l₁ - l₀)) := by
  exact QuartetReplication.replicated_contrast W l₀ l₁

omit finiteI in
theorem marginal_ratio (p : Ω → ℝ) (Y : I → Ω → K) (q r : I → K → ℝ)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ i x, reportMass p Y i x = r i x)
    (hq : ∀ i, ∑ x, q i x = 1) (i : I) :
    ∑ ω, p ω * (q i (Y i ω) / r i (Y i ω)) = 1 := by
  exact QuartetReplication.marginal_ratio p Y q r hr hY hq i

theorem exponential_step (p : Ω → ℝ) (Y : I → Ω → K) (w : I → ℝ) (q r : I → K → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ i x, reportMass p Y i x = r i x)
    (hq0 : ∀ i x, 0 < q i x) (hq : ∀ i, ∑ x, q i x = 1) :
    ∑ ω, p ω * exp (contrast w Y q r ω) ≤ 1 := by
  exact QuartetReplication.exponential_step p Y w q r hp hw hws hr hY hq0 hq

omit finiteK finiteΩ in
theorem score_difference (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ)
    (hq : ∀ h i x, 0 < q h i x) (hr : ∀ i x, 0 < r i x) (h : List Ω) :
    logCapital w Y q r h = predictionScore w Y q h - fitScore w Y r h := by
  exact QuartetReplication.score_difference w Y q r hq hr h

omit finiteI finiteK in
theorem crossing_budget (law : List Ω → Ω → ℝ) (flag : List Ω → Bool)
    (v : List Ω → ℝ) (b : ℝ) (hp : ∀ h ω, 0 ≤ law h ω)
    (hstep : ∀ h, ∑ ω, law h ω * exp (v (ω :: h)) ≤ exp (v h))
    (hflag : ∀ h, flag h = true → b ≤ v h) (n : ℕ) (h : List Ω) :
    crossingMass law flag n h * exp b ≤ exp (v h) := by
  exact QuartetReplication.crossing_budget law flag v b hp hstep hflag n h

theorem anytime_contrast (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ) (b : ℝ) (flag : List Ω → Bool)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x)
    (hq0 : ∀ h i x, 0 < q h i x) (hq : ∀ h i, ∑ x, q h i x = 1)
    (hf : ∀ h, flag h = true → b ≤ predictionScore w Y q h - fitScore w Y r h)
    (n : ℕ) : crossingMass law flag n [] ≤ exp (-b) := by
  exact QuartetReplication.anytime_contrast law w Y q r b flag hp hw hws hr hY hq0 hq hf n

omit finiteI finiteK finiteΩ in
theorem selection_le (cap d : ℕ) (accept : ℕ → Prop) (hd : d ≤ cap) (ha : accept d) :
    selectRank cap accept ≤ d := by
  exact QuartetReplication.selection_le cap d accept hd ha

omit finiteI finiteK finiteΩ in
theorem selection_lower (cap d : ℕ) (accept : ℕ → Prop) (hd : d ≤ cap)
    (ha : ∀ j < d, ¬accept j) : d ≤ selectRank cap accept := by
  exact QuartetReplication.selection_lower cap d accept hd ha

theorem anytime_selection (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ) (b : ℝ)
    (family : ℕ → (I → K → ℝ) → Prop) (cap d n : ℕ) (hd : d ≤ cap)
    (hmem : family d r)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x)
    (hq0 : ∀ h i x, 0 < q h i x) (hq : ∀ h i, ∑ x, q h i x = 1) :
    crossingMass law (excessFlag family cap d w Y q b) n [] ≤ exp (-b) := by
  exact QuartetReplication.anytime_selection law w Y q r b family cap d n hd hmem hp hw hws hr hY hq0 hq

omit finiteI finiteK finiteΩ in
theorem cell_distance (a r : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    (a-r)^2 / 4 ≤ a * log a - a * log r + (r-a) := by
  exact QuartetReplication.cell_distance a r ha ha1 hr hr1

omit finiteI finiteΩ in
theorem report_distance (a r : K → ℝ) (ha : ∀ x, 0 ≤ a x) (has : ∑ x, a x = 1)
    (hr : ∀ x, 0 < r x) (hrs : ∑ x, r x = 1) :
    ∑ x, (a x - r x)^2 / 4 ≤ (∑ x, a x * log (a x)) - ∑ x, a x * log (r x) := by
  exact QuartetReplication.report_distance a r ha has hr hrs

omit finiteΩ in
theorem empirical_gap (w : I → ℝ) (a r : I → K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (hr : ∀ i x, 0 < r i x) (hrs : ∀ i, ∑ x, r i x = 1) :
    ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4 ≤
      (∑ i, w i * ∑ x, a i x * log (a i x)) - ∑ i, w i * ∑ x, a i x * log (r i x) := by
  exact QuartetReplication.empirical_gap w a r hw ha has hr hrs

omit finiteΩ in
theorem fit_grouped (w : I → ℝ) (Y : I → Ω → K) (r : I → K → ℝ) (h : List Ω) :
    fitScore w Y r h = ∑ i, w i * ∑ x, tally Y i x h * log (r i x) := by
  exact QuartetReplication.fit_grouped w Y r h

omit finiteΩ in
theorem fit_frequencies (w : I → ℝ) (Y : I → Ω → K) (a r : I → K → ℝ) (h : List Ω)
    (he : ∀ i x, tally Y i x h = h.length * a i x) :
    fitScore w Y r h = h.length * ∑ i, w i * ∑ x, a i x * log (r i x) := by
  exact QuartetReplication.fit_frequencies w Y a r h he

omit finiteΩ in
theorem exclusion (w : I → ℝ) (Y : I → Ω → K) (a r : I → K → ℝ) (h : List Ω)
    (q : List Ω → I → K → ℝ) (b penalty : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (hr : ∀ i x, 0 < r i x) (hrs : ∀ i, ∑ x, r i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (regret : fitScore w Y a h ≤ predictionScore w Y q h + penalty)
    (gap : b + penalty ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    b ≤ predictionScore w Y q h - fitScore w Y r h := by
  exact QuartetReplication.exclusion w Y a r h q b penalty hw ha has hr hrs he regret gap

omit finiteΩ in
theorem reject_ranks (w : I → ℝ) (Y : I → Ω → K) (a : I → K → ℝ) (h : List Ω)
    (q : List Ω → I → K → ℝ) (b penalty : ℝ)
    (family : ℕ → (I → K → ℝ) → Prop) (cap d : ℕ) (hd : d ≤ cap)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (regret : fitScore w Y a h ≤ predictionScore w Y q h + penalty)
    (sep : ∀ j < d, ∀ r, family j r → (∀ i x, 0 < r i x) ∧ (∀ i, ∑ x, r i x = 1) ∧
      b + penalty ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    d ≤ selectRank cap (accepted family w Y q b h) := by
  exact QuartetReplication.reject_ranks w Y a h q b penalty family cap d hd hw ha has he regret sep

omit finiteI finiteΩ in
theorem log_type_bound (k : K → ℕ) (a : K → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hs : ∑ x, a x = 1) (support : ∀ x, a x = 0 → k x = 0) :
    exp (∑ x, k x * log (a x)) * (↑(∑ x, k x).factorial : ℝ) ≤
      ∏ x, (↑(k x).factorial : ℝ) := by
  exact QuartetReplication.log_type_bound k a ha hs support

omit finiteI finiteK finiteΩ in
theorem count_identity (Y : I → Ω → K) (h : List Ω) (i : I) (x : K) :
    tally Y i x h = hits Y i x h := by
  exact QuartetReplication.count_identity Y h i x

omit finiteI finiteΩ in
theorem hits_sum (Y : I → Ω → K) (h : List Ω) (i : I) :
    ∑ x, hits Y i x h = h.length := by
  exact QuartetReplication.hits_sum Y h i

omit finiteI finiteK finiteΩ in
theorem addOne_distribution (Y : I → Ω → Fin 3) (h : List Ω) (i : I) :
    (∀ x, 0 < addOne Y h i x) ∧ ∑ x, addOne Y h i x = 1 := by
  exact QuartetReplication.addOne_distribution Y h i

omit finiteI finiteΩ in
theorem update_product (Y : I → Ω → K) (h : List Ω) (i : I) (ω : Ω) :
    (∏ x, (hits Y i x (ω :: h)).factorial) =
      (∏ x, (hits Y i x h).factorial) * (hits Y i (Y i ω) h + 1) := by
  exact QuartetReplication.update_product Y h i ω

omit finiteI finiteK finiteΩ in
theorem row_factorial (Y : I → Ω → Fin 3) (h : List Ω) (i : I) :
    exp (rowPrediction Y i h) * ((h.length + 2).factorial : ℝ) =
      2 * ∏ x, ((hits Y i x h).factorial : ℝ) := by
  exact QuartetReplication.row_factorial Y h i

omit finiteI finiteK finiteΩ in
theorem regret_cell (Y : I → Ω → Fin 3) (h : List Ω) (i : I)
    (a : Fin 3 → ℝ) (ha : ∀ x, 0 ≤ a x) (has : ∑ x, a x = 1)
    (he : ∀ x, tally Y i x h = h.length * a x) :
    (∑ x, tally Y i x h * log (a x)) ≤ rowPrediction Y i h + regretBound h.length := by
  exact QuartetReplication.regret_cell Y h i a ha has he

omit finiteK finiteΩ in
theorem prediction_grouped (w : I → ℝ) (Y : I → Ω → Fin 3) (h : List Ω) :
    predictionScore w Y (addOne Y) h = ∑ i, w i * rowPrediction Y i h := by
  exact QuartetReplication.prediction_grouped w Y h

omit finiteK finiteΩ in
theorem predictor_regret (w : I → ℝ) (Y : I → Ω → Fin 3)
    (a : I → Fin 3 → ℝ) (h : List Ω)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x) :
    fitScore w Y a h ≤ predictionScore w Y (addOne Y) h + regretBound h.length := by
  exact QuartetReplication.predictor_regret w Y a h hw hws ha has he

omit finiteK in
theorem rank_control (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → Fin 3)
    (r : I → Fin 3 → ℝ) (b : ℝ) (family : ℕ → (I → Fin 3 → ℝ) → Prop)
    (cap d n : ℕ) (hd : d ≤ cap) (hmem : family d r)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x) :
    crossingMass law (excessFlag family cap d w Y (addOne Y) b) n [] ≤ exp (-b) := by
  exact QuartetReplication.rank_control law w Y r b family cap d n hd hmem hp hw hws hr hY

omit finiteK finiteΩ in
theorem rank_power (w : I → ℝ) (Y : I → Ω → Fin 3) (a : I → Fin 3 → ℝ) (h : List Ω)
    (b : ℝ) (family : ℕ → (I → Fin 3 → ℝ) → Prop) (cap d : ℕ) (hd : d ≤ cap)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (sep : ∀ j < d, ∀ r, family j r → (∀ i x, 0 < r i x) ∧ (∀ i, ∑ x, r i x = 1) ∧
      b + regretBound h.length ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    d ≤ selectRank cap (accepted family w Y (addOne Y) b h) := by
  exact QuartetReplication.rank_power w Y a h b family cap d hd hw hws ha has he sep

end QuartetReplicationChallenge
