module
public import HeterotachyAlignment.Main
public section

namespace HeterotachyAlignmentChallenge
open HeterotachyAlignment
open scoped BigOperators Topology
open Finset

section
open HeterotachyAlignment
theorem baseline_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (S : Finset Leaf) (x : Pattern α) : 0 < baseline M S x :=
  HeterotachyAlignment.baseline_pos M S x
end

section
open HeterotachyAlignment
theorem mixed_pos {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (x : Pattern α) :
    0 < mixed M σ S x :=
  HeterotachyAlignment.mixed_pos M σ hs S x
end

section
open HeterotachyAlignment
theorem constant_interaction_pos {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    0 < interaction M (fun _ => b) :=
  HeterotachyAlignment.constant_interaction_pos M b
end

section
open HeterotachyAlignment
theorem kernel_normalized {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : ℝ) (a : α) :
    ∑ b, kernel M.freq u a b = 1 :=
  HeterotachyAlignment.kernel_normalized M u a
end

section
open HeterotachyAlignment
theorem kernel_stationary {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : ℝ) (b : α) :
    ∑ a, M.freq a * kernel M.freq u a b = M.freq b :=
  HeterotachyAlignment.kernel_stationary M u b
end

section
open HeterotachyAlignment
theorem emission_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (i : Leaf) (x : Pattern α) :
    emission M u {i} x = M.freq (x i) :=
  HeterotachyAlignment.emission_singleton M u i x
end

section
open HeterotachyAlignment
theorem baseline_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (i : Leaf) (x : Pattern α) : baseline M {i} x = M.freq (x i) :=
  HeterotachyAlignment.baseline_singleton M i x
end

section
open HeterotachyAlignment
theorem mixed_singleton {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (i : Leaf) (x : Pattern α) : mixed M σ {i} x = M.freq (x i) :=
  HeterotachyAlignment.mixed_singleton M σ i x
end

section
open HeterotachyAlignment
theorem emission_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (u : Leaf → ℝ) (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, emission M u Finset.univ y) = emission M u S x :=
  HeterotachyAlignment.emission_marginal M u S x
end

section
open HeterotachyAlignment
theorem emission_normalized {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (u : Leaf → ℝ) :
    ∑ x : Pattern α, emission M u Finset.univ x = 1 :=
  HeterotachyAlignment.emission_normalized M u
end

section
open HeterotachyAlignment
theorem baseline_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, baseline M Finset.univ y) = baseline M S x :=
  HeterotachyAlignment.baseline_marginal M S x
end

section
open HeterotachyAlignment
theorem mixed_marginal {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (S : Finset Leaf) (x : Pattern α) :
    (∑ y : Pattern α with ∀ i ∈ S, y i = x i, mixed M σ Finset.univ y) = mixed M σ S x :=
  HeterotachyAlignment.mixed_marginal M σ S x
end

section
open HeterotachyAlignment
theorem baseline_normalized {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α) :
    ∑ x : Pattern α, baseline M Finset.univ x = 1 :=
  HeterotachyAlignment.baseline_normalized M
end

section
open HeterotachyAlignment
theorem mixed_normalized {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) : ∑ x : Pattern α, mixed M σ Finset.univ x = 1 :=
  HeterotachyAlignment.mixed_normalized M σ
end

section
open HeterotachyAlignment
theorem singleton_normalized {α : Type} [Fintype α] (M : QuartetModel α) :
    ∑ x : Pattern α, singletonLikelihood M x = 1 :=
  HeterotachyAlignment.singleton_normalized M
end

section
open HeterotachyAlignment
theorem proper_marginals {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (S : Finset Leaf) (hS : S ≠ Finset.univ)
    (x : Pattern α) :
    mixed M σ S x = baseline M S x :=
  HeterotachyAlignment.proper_marginals M σ hs S hS x
end

section
open HeterotachyAlignment
theorem full_interaction {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : Pattern α) :
    mixed M σ Finset.univ x = baseline M Finset.univ x + σ * interaction M x :=
  HeterotachyAlignment.full_interaction M σ hs x
end

section
open HeterotachyAlignment
theorem fixed_alternatives {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    (∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, mixed M σ S x) =
    ∑ P ∈ univ.erase allHomologous, prior.mass P * ∏ S ∈ P, baseline M S x :=
  HeterotachyAlignment.fixed_alternatives M σ hs prior x
end

section
open HeterotachyAlignment
theorem odds_multiplier {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (prior : AlignmentPrior) (x : Pattern α) :
    odds prior (mixed M σ) x / odds prior (baseline M) x =
      mixed M σ Finset.univ x / baseline M Finset.univ x :=
  HeterotachyAlignment.odds_multiplier M σ hs prior x
end

section
open HeterotachyAlignment
theorem constant_posterior_order {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (prior : AlignmentPrior) (b : α) :
    posteriorOfFull prior (mixed M (-1)) (fun _ => b) <
      posteriorOfFull prior (baseline M) (fun _ => b) ∧
    posteriorOfFull prior (baseline M) (fun _ => b) <
      posteriorOfFull prior (mixed M 1) (fun _ => b) :=
  HeterotachyAlignment.constant_posterior_order M prior b
end

section
open HeterotachyAlignment
theorem column_product {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) {ι : Type} (J : Finset ι)
    (S : ι → Finset Leaf) (x : ι → Pattern α) :
    (∏ j ∈ J, mixed M σ (S j) (x j)) / (∏ j ∈ J, baseline M (S j) (x j)) =
      ∏ j ∈ J with S j = univ,
        (1 + σ * interaction M (x j) / baseline M univ (x j)) :=
  HeterotachyAlignment.column_product M σ hs J S x
end

section
open HeterotachyAlignment
theorem weighted_regret {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : ℝ) (lo : 0 ≤ prior) (hi : prior ≤ 1)
    (decoder : Pattern α → Prop) (T : Finset (Pattern α))
    (wrong : ∀ x, x ∈ T ↔ ¬ (decoder x ↔
      weightedPrefersFull prior (mixed M 1 Finset.univ x) (singletonLikelihood M x))) :
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    risk M prior decoder - risk M prior correct =
      ∑ x ∈ T, |prior * mixed M 1 Finset.univ x - (1 - prior) * singletonLikelihood M x| :=
  HeterotachyAlignment.weighted_regret M prior lo hi decoder T wrong
end

section
open HeterotachyAlignment
theorem weighted_regret_lower {α : Type} [Fintype α] [DecidableEq α] (M : QuartetModel α)
    (prior : ℝ) (lo : 0 ≤ prior) (hi : prior ≤ 1)
    (decoder : Pattern α → Prop) (T : Finset (Pattern α))
    (wrong : ∀ x ∈ T, ¬ (decoder x ↔
      weightedPrefersFull prior (mixed M 1 Finset.univ x) (singletonLikelihood M x))) :
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ∑ x ∈ T, |prior * mixed M 1 Finset.univ x - (1 - prior) * singletonLikelihood M x| ≤
      risk M prior decoder - risk M prior correct :=
  HeterotachyAlignment.weighted_regret_lower M prior lo hi decoder T wrong
end

section
open HeterotachyAlignment
theorem decoding_reversal_and_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) (prior : ℝ)
    (hlo : M.freq b ^ 4 /
        (M.freq b ^ 4 + mixed M 1 Finset.univ (fun _ => b)) < prior)
    (hhi : prior <
      M.freq b ^ 4 / (M.freq b ^ 4 + baseline M Finset.univ (fun _ => b))) :
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    ¬ homogeneous (fun _ => b) ∧ correct (fun _ => b) ∧
      prior * mixed M 1 Finset.univ (fun _ => b) - (1 - prior) * M.freq b ^ 4 ≤
        risk M prior homogeneous - risk M prior correct :=
  HeterotachyAlignment.decoding_reversal_and_loss M b prior hlo hhi
end

section
open HeterotachyAlignment
theorem midpoint_loss {α : Type} [Fintype α] [DecidableEq α]
    (M : QuartetModel α) (b : α) :
    let p := baseline M Finset.univ (fun _ => b)
    let d := mixed M 1 Finset.univ (fun _ => b) - p
    let v := M.freq b ^ 4
    let prior := v / (v + p + d / 2)
    let homogeneous := fun x => weightedPrefersFull prior
      (baseline M Finset.univ x) (singletonLikelihood M x)
    let correct := fun x => weightedPrefersFull prior
      (mixed M 1 Finset.univ x) (singletonLikelihood M x)
    prior * d / 2 ≤ risk M prior homogeneous - risk M prior correct :=
  HeterotachyAlignment.midpoint_loss M b
end

section
open HeterotachyAlignment
theorem decision_threshold (α p v w₁ w₄ : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hp : 0 < p) (hv : 0 < v) (hw : 0 ≤ w₁) (hc : 0 < w₄) :
    4 * w₁ * (1 - fullPosterior α p v) < w₄ * fullPosterior α p v ↔
      4 * w₁ * v / (4 * w₁ * v + w₄ * p) < α :=
  HeterotachyAlignment.decision_threshold α p v w₁ w₄ ha ha' hp hv hw hc
end

section
open HeterotachyAlignment
theorem pair_weight_prefers_full (α p v : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hp : 0 < p) (hv : 0 < v) :
    4 * 0 * (1 - fullPosterior α p v) < 6 * fullPosterior α p v :=
  HeterotachyAlignment.pair_weight_prefers_full α p v ha ha' hp hv
end

section
open HeterotachyAlignment
theorem profile_rates (s : ℝ) (hs : 0 ≤ s) :
    0 < profileA s ∧ profileA s ≤ 1 ∧ 0 < profileB s :=
  HeterotachyAlignment.profile_rates s hs
end

section
open HeterotachyAlignment
theorem profile_zero_limit :
    Filter.Tendsto profileA (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
      Filter.Tendsto profileB (nhdsWithin 0 {0}ᶜ) (nhds (1 / 19)) :=
  HeterotachyAlignment.profile_zero_limit
end

section
open HeterotachyAlignment
theorem profile_frequency (s : ℝ) (hs : 0 ≤ s) :
    profileH s = Real.exp s / (19 + Real.exp s) :=
  HeterotachyAlignment.profile_frequency s hs
end

section
open HeterotachyAlignment
theorem profile_balance (s : ℝ) (hs : 0 ≤ s) :
    profileH s * profileA s = (1 - profileH s) * profileB s :=
  HeterotachyAlignment.profile_balance s hs
end

section
open HeterotachyAlignment
theorem profile_decay (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(1 + profileB s) * t) ∧
    Real.exp (-(1 + profileB s) * t) ≤ Real.exp (-(profileA s + profileB s) * t) ∧
    Real.exp (-(profileA s + profileB s) * t) ≤ 1 :=
  HeterotachyAlignment.profile_decay s t hs ht
end

section
open HeterotachyAlignment
theorem profile_row_formula (h e f : ℝ) (fav i j : Fin 20) :
    profileRow h e f fav i j =
      if j = fav then profileFav h e fav i else
      (1 - profileFav h e fav i) / 19 +
        (if i = fav then 0 else f) * ((if j = i then 1 else 0) - 1 / 19) :=
  HeterotachyAlignment.profile_row_formula h e f fav i j
end

section
open HeterotachyAlignment
theorem profile_row_sum (h e f : ℝ) (fav i : Fin 20) :
    ∑ j, profileRow h e f fav i j = 1 :=
  HeterotachyAlignment.profile_row_sum h e f fav i
end

section
open HeterotachyAlignment
theorem profile_row_nonneg (h e f : ℝ) (fav i j : Fin 20)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hf : 0 ≤ f) (hfe : f ≤ e) (he : e ≤ 1) :
    0 ≤ profileRow h e f fav i j :=
  HeterotachyAlignment.profile_row_nonneg h e f fav i j hh h1 hf hfe he
end

section
open HeterotachyAlignment
theorem profile_stochastic (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (fav i : Fin 20) :
    (∀ j, 0 ≤ profileTransition s t fav i j) ∧ ∑ j, profileTransition s t fav i j = 1 :=
  HeterotachyAlignment.profile_stochastic s t hs ht fav i
end

section
open HeterotachyAlignment
theorem profile_row_composition (h e f r u : ℝ) (fav i k : Fin 20) :
    (∑ j, profileRow h e f fav i j * profileRow h r u fav j k) =
      profileRow h (e * r) (f * u) fav i k :=
  HeterotachyAlignment.profile_row_composition h e f r u fav i k
end

section
open HeterotachyAlignment
theorem profile_semigroup (s t u : ℝ) (fav i k : Fin 20) :
    (∑ j, profileTransition s t fav i j * profileTransition s u fav j k) =
      profileTransition s (t + u) fav i k :=
  HeterotachyAlignment.profile_semigroup s t u fav i k
end

section
open HeterotachyAlignment
theorem profile_identity (s : ℝ) (fav i j : Fin 20) :
    profileTransition s 0 fav i j = if i = j then 1 else 0 :=
  HeterotachyAlignment.profile_identity s fav i j
end

section
open HeterotachyAlignment
theorem profile_generator (s : ℝ) (hs : 0 ≤ s) (fav i j : Fin 20) :
    HasDerivAt (fun t => profileTransition s t fav i j) (profileGenerator s fav i j) 0 :=
  HeterotachyAlignment.profile_generator s hs fav i j
end

section
open HeterotachyAlignment
theorem profile_stationary (h e f : ℝ) (fav j : Fin 20) :
    (∑ i, (if i = fav then h else (1 - h) / 19) * profileRow h e f fav i j) =
      if j = fav then h else (1 - h) / 19 :=
  HeterotachyAlignment.profile_stationary h e f fav j
end

section
open HeterotachyAlignment
theorem profile_mean_rate (s : ℝ) (fav : Fin 20) :
    (∑ i, (if i = fav then profileH s else (1 - profileH s) / 19) *
      (-profileGenerator s fav i i)) =
      profileH s * profileA s + (1 - profileH s) * (18 / 19 + profileB s) :=
  HeterotachyAlignment.profile_mean_rate s fav
end

section
open HeterotachyAlignment
theorem profile_mean_positive (s : ℝ) (hs : 0 ≤ s) :
    0 < profileH s * profileA s + (1 - profileH s) * (18 / 19 + profileB s) :=
  HeterotachyAlignment.profile_mean_positive s hs
end

section
open HeterotachyAlignment
theorem profile_generator_balance (s : ℝ) (hs : 0 ≤ s) (fav i j : Fin 20) :
    (if i = fav then profileH s else (1 - profileH s) / 19) * profileGenerator s fav i j =
    (if j = fav then profileH s else (1 - profileH s) / 19) * profileGenerator s fav j i :=
  HeterotachyAlignment.profile_generator_balance s hs fav i j
end

section
open HeterotachyAlignment
theorem profile_neutral (t : ℝ) (fav i j : Fin 20) :
    profileTransition 0 t fav i j =
      kernel (fun _ => 1 / 20) (Real.exp (-t / (19 / 20))) i j :=
  HeterotachyAlignment.profile_neutral t fav i j
end

section
open HeterotachyAlignment
theorem pair_error_range {α : Type} [DecidableEq α] (R P : Finset α) :
    let pairRecall := ((R ∩ P).card : ℝ) / R.card
    let precision := ((R ∩ P).card : ℝ) / P.card
    0 ≤ 1 - (pairRecall + precision) / 2 ∧ 1 - (pairRecall + precision) / 2 ≤ 1 :=
  HeterotachyAlignment.pair_error_range R P
end

section
open HeterotachyAlignment
theorem paired_error {α : Type} [DecidableEq α] (R P Q : Finset α) :
    let pairRecall := fun A : Finset α => ((R ∩ A).card : ℝ) / R.card
    let precision := fun A : Finset α => ((R ∩ A).card : ℝ) / A.card
    let error := fun A => 1 - (pairRecall A + precision A) / 2
    let lost := (R ∩ Q) \ P
    let gained := (R ∩ P) \ Q
    error P - error Q =
      (((lost.card : ℝ) - gained.card) / R.card + (precision Q - precision P)) / 2 :=
  HeterotachyAlignment.paired_error R P Q
end

section
open HeterotachyAlignment
theorem paired_sample_bound {α : Type} [DecidableEq α] (n : ℕ)
    (R P Q : Fin n → Finset α) :
    let pairRecall := fun (i : Fin n) (A : Finset α) => ((R i ∩ A).card : ℝ) / (R i).card
    let precision := fun (i : Fin n) (A : Finset α) => ((R i ∩ A).card : ℝ) / A.card
    let error := fun i A => 1 - (pairRecall i A + precision i A) / 2
    |(∑ i, (error i (P i) - error i (Q i))) / n| ≤
      (∑ i : Fin n, (((((R i ∩ Q i) \ P i).card : ℝ) + ((R i ∩ P i) \ Q i).card) / (R i).card +
        |precision i (Q i) - precision i (P i)|)) / (2 * n) :=
  HeterotachyAlignment.paired_sample_bound n R P Q
end

section
open HeterotachyAlignment
theorem paired_se (n : ℕ) (hn : 1 < n) (a b : Fin n → ℝ) :
    let d := fun i => a i - b i
    let mean := (∑ i, d i) / n
    let se := Real.sqrt ((∑ i, (d i - mean)^2) / ((n : ℝ) * (n - 1)))
    se ^ 2 = (n * (∑ i, (d i)^2) - (∑ i, d i)^2) / ((n : ℝ)^2 * (n - 1)) :=
  HeterotachyAlignment.paired_se n hn a b
end

section
open HeterotachyAlignment
theorem sister_match (a : Fin 20) (u v : ℝ) :
    (∑ y : Fin 20, kernel (fun _ => 1/20) u a y * kernel (fun _ => 1/20) v a y) =
    1/20 + 19/20 * u * v :=
  HeterotachyAlignment.sister_match a u v
end

section
open HeterotachyAlignment
theorem block_covariance (u δ : ℝ) (hd : 0 < δ) :
    let m := fun i j => 1/20 + 19/20 * (u + δ * bitSign i) * (u + δ * bitSign j)
    let avg := (∑ i, ∑ j, m i j) / 4
    let cov := (∑ i, ∑ j, (m i j)^2) / 4 - avg^2
    avg = 1/20 + 19/20 * u^2 ∧
      cov = (19/20)^2 * (2*u^2*δ^2 + δ^4) ∧ 0 < cov :=
  HeterotachyAlignment.block_covariance u δ hd
end

end HeterotachyAlignmentChallenge
