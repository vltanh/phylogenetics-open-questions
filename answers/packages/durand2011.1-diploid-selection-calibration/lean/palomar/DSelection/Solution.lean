module

public import DSelection.Threshold
public import DSelection.Terminal
public import DSelection.Linked
public import DSelection.Bounds
public import DSelection.Positions
public import DSelection.Calibration

@[expose] public section
namespace DSelectionChallenge
open DSelection Finset

theorem avg_reweight {S : Type*} [Fintype S] (p w f : S → ℝ) :
    avg (reweight p w) f = avg p (fun x => w x * f x) / avg p w := by
  exact DSelection.avg_reweight p w f

theorem reweight_law {S : Type*} [Fintype S] (p w : S → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    Law (reweight p w) := by
  exact DSelection.reweight_law p w hp hw pos

theorem general_reweight {S : Type*} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q)
    (supp : ∀ y, p y = 0 → q y = 0) :
    (∀ y, 0 ≤ q y / p y) ∧ avg p (fun y => q y / p y) = 1 ∧
      reweight p (fun y => q y / p y) = q := by
  exact DSelection.general_reweight p q hp hq supp

theorem any_joint_laws {S : Type*} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) :
    ∃ b w t : S → ℝ, Law b ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ t x) ∧ avg b w = 1 ∧
      avg b t = 1 ∧ reweight b w = p ∧ reweight b t = q := by
  exact DSelection.any_joint_laws p q hp hq

theorem marginal_viability {H : Type*} [Fintype H] (p : H → ℝ) (W : H → H → ℝ) :
    diploidMarginal p W = reweight p (fun y => avg p (W y)) := by
  exact DSelection.marginal_viability p W

theorem additive_viability {H : Type*} [Fintype H] (p u : H → ℝ) (hp : Law p)
    (mean : avg p u = 0) :
    diploidMarginal p (fun y t => 1 + u y + u t) = reweight p (fun y => 1 + u y) := by
  exact DSelection.additive_viability p u hp mean

theorem selected_change {S : Type*} [Fintype S] (p w f : S → ℝ) (h : 0 < avg p w) :
    avg (reweight p w) f - avg p f = covar p w f / avg p w := by
  exact DSelection.selected_change p w f h

theorem offspring_choices {H : Type*} [Fintype H] (n : ℕ) (p w : H → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    let P := fun a : Fin n → H => ∏ i, p (a i)
    let W := fun a : Fin n → H => ∏ i, w (a i)
    Law P ∧ (∀ a, 0 ≤ W a) ∧ avg P W = (avg p w)^n ∧ 0 < avg P W ∧
      ∀ a, reweight P W a = ∏ i, reweight p w (a i) := by
  exact DSelection.offspring_choices n p w hp hw pos

theorem transition_law {S : Type*} [Fintype S] (s : Stage S) (hs : s.valid) (x : S)
    (on : Bool) : Law (s.row on x) := by
  exact DSelection.transition_law s hs x on

theorem history_law {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (on : Bool) (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ value on ss f x ∧ value on ss (fun _ => 1) x = 1 := by
  exact DSelection.history_law ss ok on f hf x

theorem history_center {S : Type*} [Fintype S] (on : Bool) (ss : List (Stage S))
    (f g : S → ℝ) (c : ℝ) (x : S) :
    value on ss (fun y => f y - c * g y) x = value on ss f x - c * value on ss g x := by
  exact DSelection.history_center on ss f g c x

theorem payoff_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (f : S → ℝ) (x : S) :
    value true ss f x - value false ss f x = response ss f x := by
  exact DSelection.payoff_response ss ok f x

theorem ratio_response {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (u v : S → ℝ) (x : S) (h0 : 0 < value false ss v x) (h1 : 0 < value true ss v x) :
    ratio true ss u v x - ratio false ss u v x =
      response ss (fun y => u y - ratio false ss u v x * v y) x / value true ss v x := by
  exact DSelection.ratio_response ss ok u v x h0 h1

theorem conditioning_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (C : S → PatternCounts) (f : ℝ → ℝ)
    (x : S) (a : 0 < value false ss (observed ∘ C) x)
    (b : 0 < value true ss (observed ∘ C) x) :
    let r := ratio false ss (report f ∘ C) (observed ∘ C) x
    ratio true ss (report f ∘ C) (observed ∘ C) x - r =
      response ss (fun y => observed (C y) * (f (ratioPayoff (C y)) - r)) x /
        value true ss (observed ∘ C) x := by
  exact DSelection.conditioning_response ss ok C f x a b

theorem centered_comparison {S : Type*} [Fintype S] (p q u v : S → ℝ)
    (a : 0 < avg p v) (b : 0 < avg q v) :
    avg q u / avg q v - avg p u / avg p v =
      (∑ x, ∑ y, p x * q y * (u y * v x - u x * v y)) / (avg p v * avg q v) := by
  exact DSelection.centered_comparison p q u v a b

theorem terminal_response {S : Type*} [Fintype S] (p q : S → ℝ)
    (C : S → PatternCounts) (f : ℝ → ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg q (observed ∘ C)) :
    conditional q C f - conditional p C f =
      (∑ x, ∑ y, p x * q y * observed (C x) * observed (C y) *
        (f (ratioPayoff (C y)) - f (ratioPayoff (C x)))) /
        (avg p (observed ∘ C) * avg q (observed ∘ C)) := by
  exact DSelection.terminal_response p q C f a b

theorem upper_set_test {S : Type*} [Fintype S] (R : S → S → Prop) (p w g : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w)
    (pos : 0 < avg p w) (gain : 0 ≤ avg p (fun x => w x * g x)) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧
      0 < avg p u ∧ 0 ≤ avg p (fun x => u x * g x) := by
  exact DSelection.upper_set_test R p w g hp hw inc pos gain

theorem fitness_threshold {S : Type*} [Fintype S] (R : S → S → Prop) (p w f : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w) (pos : 0 < avg p w) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧ 0 < avg p u ∧
      avg (reweight p w) f ≤ avg (reweight p u) f := by
  exact DSelection.fitness_threshold R p w f hp hw inc pos

theorem threshold_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s) (f : S → ℝ) :
    ∃ ts, cutVersion R ss ts ∧ ∀ x, value true ss f x ≤ value true ts f x := by
  exact DSelection.threshold_policy R ss ok f

theorem history_zero {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (hz : value true ss v x = 0) :
    value true ss u x = 0 := by
  exact DSelection.history_zero ss ok u v hv hu x hz

theorem threshold_ratio {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (r : ℝ) :
    (∃ ts, ts.map Stage.base = ss.map Stage.base ∧ (∀ s ∈ ts, upgrades R s) ∧
      0 < value true ts v x ∧ r < ratio true ts u v x) ↔
    (∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧ r < ratio true ts u v x) := by
  exact DSelection.threshold_ratio R ss u v hv hu x r

theorem finite_policies {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) :
    ∃ L : Finset (List (Stage S)), ∀ ts, ts ∈ L ↔ cutVersion R ss ts := by
  exact DSelection.finite_policies R ss

theorem optimal_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s)
    (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x) (hu : ∀ x, v x = 0 → u x = 0)
    (x : S) (pos : 0 < value true ss v x) :
    ∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧
      ∀ ws, ws.map Stage.base = ss.map Stage.base → (∀ s ∈ ws, upgrades R s) →
        0 < value true ws v x → ratio true ws u v x ≤ ratio true ts u v x := by
  exact DSelection.optimal_policy R ss ok u v hv hu x pos

theorem more_derived {I : Type*} [Fintype I] (x y y' z : I → Bool)
    (inc : alleleOrder y y') :
    (patterns x y z).1 ≤ (patterns x y' z).1 ∧ (patterns x y' z).2 ≤ (patterns x y z).2 := by
  exact DSelection.more_derived x y y' z inc

theorem ratio_bounds (c : PatternCounts) : -1 ≤ ratioPayoff c ∧ ratioPayoff c ≤ 1 := by
  exact DSelection.ratio_bounds c

theorem ratio_monotone (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (hc : c.1 + c.2 ≠ 0) (hd : d.1 + d.2 ≠ 0) :
    ratioPayoff c ≤ ratioPayoff d := by
  exact DSelection.ratio_monotone c d aa bb hc hd

theorem centered_order (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (f : ℝ → ℝ) (hf : Monotone f) (r : ℝ) (lo : f (-1) ≤ r) (hi : r ≤ f 1) :
    report f c - r * observed c ≤ report f d - r * observed d := by
  exact DSelection.centered_order c d aa bb f hf r lo hi

theorem conditional_monotone {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C f ≤ conditional p D f := by
  exact DSelection.conditional_monotone p hp C D aa bb f hf a b

theorem directional_response {I S : Type*} [Fintype I] [Fintype S] (p : S → ℝ) (hp : Law p)
    (x y y' z : S → I → Bool) (inc : ∀ s, alleleOrder (y s) (y' s))
    (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (fun s => observed (patterns (x s) (y s) (z s))))
    (b : 0 < avg p (fun s => observed (patterns (x s) (y' s) (z s)))) :
    conditional p (fun s => patterns (x s) (y s) (z s)) f ≤
      conditional p (fun s => patterns (x s) (y' s) (z s)) f := by
  exact DSelection.directional_response p hp x y y' z inc f hf a b

theorem ratio_uninformative (c : PatternCounts) (h : c.1 + c.2 = 0) :
    ratioPayoff c = 0 := by
  exact DSelection.ratio_uninformative c h

theorem conditional_tail_order {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (r : ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C (fun t => if r ≤ t then 1 else 0) ≤
      conditional p D (fun t => if r ≤ t then 1 else 0) := by
  exact DSelection.conditional_tail_order p hp C D aa bb r a b

theorem shares (c : PatternCounts) :
    plusShare c + minusShare c = observed c ∧
    report id c = 2 * plusShare c - observed c := by
  exact DSelection.shares c

theorem panel_bound {S : Type*} [Fintype S] (n : ℕ) (a b Z r : ℝ)
    (p : S → ℝ) (C : S → PatternCounts) (h : panelMoments n a b Z r p C)
    (pos : 0 < Z) :
    feasible n a b Z r ∧ conditional p C id = 2*r/Z - 1 := by
  exact DSelection.panel_bound n a b Z r p C h pos

theorem sharp_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (h : feasible n a b Z r) :
    panelMoments n a b Z r (endpointMass n a b Z r) (endpoints n) := by
  exact DSelection.sharp_panel n size a b Z r h

theorem attainable_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (pos : 0 < Z) :
    (∃ p : Fin 5 → ℝ, ∃ C : Fin 5 → PatternCounts, panelMoments n a b Z r p C) ↔
      feasible n a b Z r := by
  exact DSelection.attainable_panel n size a b Z r pos

theorem antisymmetric_average {H : Type*} [Fintype H] (p w : H → ℝ) (g : H → H → ℝ)
    (anti : ∀ x y, g y x = -g x y) :
    paired p (reweight p w) g =
      paired p p (fun x y => (w y - w x) * g x y) / (2 * avg p w) := by
  exact DSelection.antisymmetric_average p w g anti

theorem tally_bound {I : Type*} [Fintype I] (x y z : I → Bool) :
    tally x y z + tally y x z ≤ ∑ i, if z i then 1 else 0 := by
  exact DSelection.tally_bound x y z

theorem tally_difference {I : Type*} [Fintype I] (x y z : I → Bool) :
    (tally x y z : ℝ) - tally y x z =
      ∑ i, if z i then (if y i then (1:ℝ) else 0) - (if x i then 1 else 0) else 0 := by
  exact DSelection.tally_difference x y z

theorem zero_tally_order {I : Type*} [Fintype I] (x y z : I → Bool)
    (all : ∀ i, z i = true) (h : tally y x z = 0) : alleleOrder x y := by
  exact DSelection.zero_tally_order x y z all h

theorem score_antisymmetric {I : Type*} [Fintype I] (x y z : I → Bool) :
    ratioPayoff (patterns y x z) = -ratioPayoff (patterns x y z) := by
  exact DSelection.score_antisymmetric x y z

theorem full_mask_pair {I H : Type*} [Fintype I] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (z : I → Bool) (all : ∀ i, z i = true) (w : H → ℝ)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y) (x y : H) :
    0 ≤ (w y - w x) * ratioPayoff (patterns (Y x) (Y y) z) := by
  exact DSelection.full_mask_pair small Y z all w inc x y

theorem paired_marginal {I H : Type*} [Fintype I] [Fintype H] (Y : H → I → Bool)
    (p q : H → ℝ) (hp : Law p) (hq : Law q) (z : I → Bool) :
    paired p q (fun x y => (tally (Y x) (Y y) z : ℝ) - tally (Y y) (Y x) z) =
      ∑ i, if z i then avg q (fun y => if Y y i then 1 else 0) -
        avg p (fun x => if Y x i then 1 else 0) else 0 := by
  exact DSelection.paired_marginal Y p q hp hq z

theorem one_active {I : Type*} [Fintype I] (x y z : I → Bool)
    (few : (∑ i, if z i then (1:ℕ) else 0) ≤ 1) :
    ratioPayoff (patterns x y z) = (tally x y z : ℝ) - tally y x z := by
  exact DSelection.one_active x y z few

theorem short_panel {I H : Type*} [Fintype I] [Fintype H] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (p w : H → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y)
    (marg : ∀ i, avg p (fun x => if Y x i then 1 else 0) ≤
      avg (reweight p w) (fun y => if Y y i then 1 else 0)) (z : I → Bool) :
    0 ≤ paired p (reweight p w) (fun x y => ratioPayoff (patterns (Y x) (Y y) z)) := by
  exact DSelection.short_panel small Y p w hp hw pos inc marg z

theorem viability_positive (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (x y : Fin 3 → Bool) :
    0 < viability e x y := by
  exact DSelection.viability_positive e lo hi x y

theorem viability_increasing (e : ℝ) (lo : 0 < e) (x x' y : Fin 3 → Bool)
    (inc : alleleOrder x x') (ne : x ≠ x') :
    viability e x y < viability e x' y := by
  exact DSelection.viability_increasing e lo x x' y inc ne

theorem linked_law (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) :
    Law linkedBase ∧ Law (linkedLaw e) ∧
    diploidMarginal linkedBase (linkedViability e) = linkedLaw e ∧
    reweight linkedBase (linkedFitness e) = linkedLaw e := by
  exact DSelection.linked_law e lo hi

theorem linked_marginal (e : ℝ) (i : Fin 3) :
    avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0) -
      avg linkedBase (fun x => if linkedGenome x i then 1 else 0) =
      if i = 2 then 3*e/8 else e/16 := by
  exact DSelection.linked_marginal e i

theorem linked_identities (e r : ℝ) :
    linkedPay e r (fun c => (c.1:ℝ) - c.2) = e * (1 + 3*r)/8 ∧
    linkedPay e r (fun c => (c.1:ℝ) + c.2) = (12 + 6*r + e*(1 - 3*r))/16 ∧
    linkedPay e r observed = (9-e)/16 ∧
    linkedPay e r ratioPayoff = e*(17*r-1)/64 := by
  exact DSelection.linked_identities e r

theorem linked_response (e r : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    0 < linkedPay e r observed ∧
    linkedPopulation e r = 2*e*(1 + 3*r)/(12 + 6*r + e*(1-3*r)) ∧
    linkedMean e r = e*(17*r-1)/(4*(9-e)) := by
  exact DSelection.linked_response e r lo hi r0 r1

theorem linked_reversal (e r : ℝ) (lo : 0 < e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    (∀ i, avg linkedBase (fun x => if linkedGenome x i then 1 else 0) <
      avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0)) ∧
    linkedPopulation 0 r = 0 ∧ linkedMean 0 r = 0 ∧ 0 < linkedPopulation e r ∧
    (linkedMean e r < 0 ↔ r < 1/17) := by
  exact DSelection.linked_reversal e r lo hi r0 r1

theorem diploid_frequency (x a h b : ℝ) :
    diploidMarginal (fun t : Bool => if t then x else 1-x)
      (fun i j => if i then (if j then b else h) else (if j then h else a)) true =
    selected a h b x := by
  exact DSelection.diploid_frequency x a h b

theorem scale_invariance (x a h b c : ℝ) (pos : 0 < c) :
    selected (c*a) (c*h) (c*b) x = selected a h b x := by
  exact DSelection.scale_invariance x a h b c pos

theorem pattern_factorization {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    abba a h b x z = exposure a h b x z * derived h b x ∧
    baba a h b x z = exposure a h b x z * ancestral a h x := by
  exact DSelection.pattern_factorization hw

theorem local_contrast {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    contrast (abba a h b x z) (baba a h b x z) = localD a h b x := by
  exact DSelection.local_contrast ha hh hb hx hx1 hz

theorem ordered_pair_sign {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    abba a h b x z - baba a h b x z = z*(selected a h b x-x) ∧
    (0 < localD a h b x ↔ x < selected a h b x) := by
  exact DSelection.ordered_pair_sign ha hh hb hx hx1 hz

theorem finite_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x t : ι → ℝ) :
    contrast (∑ i ∈ s, t i * derived h b (x i))
      (∑ i ∈ s, t i * ancestral a h (x i)) =
    momentD a h b (∑ i ∈ s, t i * (1 - x i)) (∑ i ∈ s, t i * x i) := by
  exact DSelection.finite_spectrum_reduction s a h b x t

theorem physical_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x z w : ι → ℝ) (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    contrast (∑ i ∈ s, w i * abba a h b (x i) (z i))
      (∑ i ∈ s, w i * baba a h b (x i) (z i)) =
    momentD a h b
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * (1 - x i))
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * x i) := by
  exact DSelection.physical_spectrum_reduction s a h b x z w hw

theorem spectrum_moments_pos {ι : Type*} (s : Finset ι) (x t : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i < 1) (ht : ∀ i ∈ s, 0 ≤ t i)
    (he : ∃ i ∈ s, 0 < t i) :
    0 < (∑ i ∈ s, t i * (1 - x i)) ∧ 0 < (∑ i ∈ s, t i * x i) := by
  exact DSelection.spectrum_moments_pos s x t hx ht he

theorem moments_realized {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    0 < V / (U + V) ∧ V / (U + V) < 1 ∧
      (U + V) * (1 - V / (U + V)) = U ∧ (U + V) * (V / (U + V)) = V := by
  exact DSelection.moments_realized hU hV

theorem moment_to_locus {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V = localD a h b (V / (U + V)) := by
  exact DSelection.moment_to_locus ha hh hb hU hV

theorem endpoint_gaps {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V - leftEnd a h =
      2 * (a * b - h^2) * V / (((h + a) * U + (b + h) * V) * (h + a)) ∧
    rightEnd h b - momentD a h b U V =
      2 * (a * b - h^2) * U / ((b + h) * ((h + a) * U + (b + h) * V)) := by
  exact DSelection.endpoint_gaps ha hh hb hU hV

theorem bounds_increasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : h^2 < a * b) :
    leftEnd a h < momentD a h b U V ∧ momentD a h b U V < rightEnd h b := by
  exact DSelection.bounds_increasing ha hh hb hU hV hdet

theorem bounds_decreasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : a * b < h^2) :
    rightEnd h b < momentD a h b U V ∧ momentD a h b U V < leftEnd a h := by
  exact DSelection.bounds_decreasing ha hh hb hU hV hdet

theorem interpolate_endpoints {a h b θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := (1 - θ) / (h + a)
    let V := θ / (b + h)
    0 < U ∧ 0 < V ∧ momentD a h b U V = (1 - θ) * leftEnd a h + θ * rightEnd h b := by
  exact DSelection.interpolate_endpoints ha hh hb hθ hθ1

theorem interval_witness {a h b d : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (between : (leftEnd a h < d ∧ d < rightEnd h b) ∨
      (rightEnd h b < d ∧ d < leftEnd a h)) :
    ∃ x, 0 < x ∧ x < 1 ∧ contrast (abba a h b x 1) (baba a h b x 1) = d := by
  exact DSelection.interval_witness ha hh hb between

theorem spectrum_independent_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = leftEnd a h) ↔ h^2 = a * b := by
  exact DSelection.spectrum_independent_iff ha hh hb

theorem constant_spectrum_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∃ c : ℝ, ∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = c) ↔ h^2 = a * b := by
  exact DSelection.constant_spectrum_iff ha hh hb

theorem inverse_odds_correction {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    ancestral a h x * abba a h b x z - derived h b x * baba a h b x z = 0 := by
  exact DSelection.inverse_odds_correction hw

theorem finite_correction {ι : Type*} (s : Finset ι) (a h b : ℝ) (x z w : ι → ℝ)
    (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    (∑ i ∈ s, w i * (ancestral a h (x i) * abba a h b (x i) (z i) -
      derived h b (x i) * baba a h b (x i) (z i))) = 0 := by
  exact DSelection.finite_correction s a h b x z w hw

theorem multiplicative_selection {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    selected 1 r (r^2) x = oddsTilt r x := by
  exact DSelection.multiplicative_selection hr hx hx1

theorem tilt_composition {r s x : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) : oddsTilt r (oddsTilt s x) = oddsTilt (r * s) x := by
  exact DSelection.tilt_composition hr hs hx hx1

theorem cumulative_selection_formula {rs : List ℝ} (hrs : ∀ r ∈ rs, 0 < r)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    cumulativeSelection rs x = oddsTilt rs.prod x := by
  exact DSelection.cumulative_selection_formula hrs hx hx1

theorem tilt_pattern_ratio {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    tiltAbba r x z = r * tiltBaba r x z := by
  exact DSelection.tilt_pattern_ratio hr hx hx1

theorem dose_contrast {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    contrast A B = doseD r := by
  exact DSelection.dose_contrast hr hB hA

theorem finite_dose_ratio {ι : Type*} (s : Finset ι) (r : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ s, A i = r * B i) :
    (∑ i ∈ s, w i * A i) = r * (∑ i ∈ s, w i * B i) := by
  exact DSelection.finite_dose_ratio s r A B w hAB

theorem two_sided_ratio {r s x z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) :
    r * twoSidedAbba r s x z = s * twoSidedBaba r s x z := by
  exact DSelection.two_sided_ratio hr hs hx hx1

theorem two_sided_contrast {r s A B : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hAB : r * A = s * B) :
    contrast A B = (s - r) / (s + r) := by
  exact DSelection.two_sided_contrast hr hs hA hB hAB

theorem finite_two_sided_ratio {ι : Type*} (q : Finset ι) (r s : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ q, r * A i = s * B i) :
    r * (∑ i ∈ q, w i * A i) = s * (∑ i ∈ q, w i * B i) := by
  exact DSelection.finite_two_sided_ratio q r s A B w hAB

theorem every_interior_contrast {d : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    0 < (1 + d) / (1 - d) ∧ doseD ((1 + d) / (1 - d)) = d := by
  exact DSelection.every_interior_contrast hd0 hd1

theorem attainable_dose {d : ℝ} (lo : -1 < d) (hi : d < 1) :
    ∃ r, 0 < r ∧ contrast (tiltAbba r (1/2) 1) (tiltBaba r (1/2) 1) = d := by
  exact DSelection.attainable_dose lo hi

theorem informative_probability {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    A / (A + B) = r / (1 + r) := by
  exact DSelection.informative_probability hr hB hA

theorem word_mass_formula (p : ℝ) (xs : List Bool) :
    wordMass p xs = p ^ xs.count true * (1 - p) ^ xs.count false := by
  exact DSelection.word_mass_formula p xs

theorem ordered_odds {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hi : x < 1) (hz : 0 < z) :
    tiltAbba r x z / (tiltAbba r x z + tiltBaba r x z) = r / (1+r) := by
  exact DSelection.ordered_odds hr hx hi hz

theorem pair_pattern_difference {a b c d K x z : ℝ}
    (hw1 : meanFitness a 1 b x ≠ 0) (hw2 : meanFitness c 1 d x ≠ 0) :
    pairAbba a b c d x z - K * pairBaba a b c d x z =
      pairExposure a b c d x z * pairPolynomial a b c d K x := by
  exact DSelection.pair_pattern_difference hw1 hw2

theorem two_sister_three_point_iff {a b c d K : ℝ} (hc : 0 < c) :
    (pairPolynomial a b c d K (1/4) = 0 ∧
      pairPolynomial a b c d K (1/2) = 0 ∧ pairPolynomial a b c d K (3/4) = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  exact DSelection.two_sister_three_point_iff hc

theorem two_sister_all_frequencies_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  exact DSelection.two_sister_all_frequencies_iff hc

theorem two_sister_interior_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, 0 < x → x < 1 → pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  exact DSelection.two_sister_interior_iff hc

theorem pair_pattern_ratio_iff {a b c d K x z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    (pairAbba a b c d x z = K * pairBaba a b c d x z) ↔
      pairPolynomial a b c d K x = 0 := by
  exact DSelection.pair_pattern_ratio_iff ha hb hc hd hx hx1 hz

theorem two_sister_universal_iff {a b c d K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ x : ℝ, 0 < x → x < 1 → pairAbba a b c d x 1 = K * pairBaba a b c d x 1) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  exact DSelection.two_sister_universal_iff ha hb hc hd

theorem selection_trial_valid {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hb : 0 < b) (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    validTrial (abba a h b x z, baba a h b x z) := by
  exact DSelection.selection_trial_valid ha hh hb hx hx1 hz hz1

theorem count_table_exact (ps : List Trial) (f : PatternCounts → ℝ) :
    (countPMF ps).sum (fun c p => p * f c) = countEval ps f := by
  exact DSelection.count_table_exact ps f

theorem count_experiment_normalized (ps : List Trial) (r : ℝ) :
    countEval ps (fun _ => r) = r := by
  exact DSelection.count_experiment_normalized ps r

theorem count_experiment_nonnegative (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (f : PatternCounts → ℝ) (hf : ∀ c, 0 ≤ f c) :
    0 ≤ countEval ps f := by
  exact DSelection.count_experiment_nonnegative ps hp f hf

theorem count_total_bernoulli (ps : List Trial) (f : ℕ → ℝ) :
    countEval ps (fun c => f (c.1 + c.2)) = bernEval (ps.map trialInfo) f := by
  exact DSelection.count_total_bernoulli ps f

theorem all_uninformative_probability (ps : List Trial) :
    countEval ps (fun c => if c.1 + c.2 = 0 then 1 else 0) = noData ps := by
  exact DSelection.all_uninformative_probability ps

theorem nonempty_conditioning_positive (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (hi : ∃ p ∈ ps, 0 < trialInfo p) :
    0 < 1 - noData ps := by
  exact DSelection.nonempty_conditioning_positive ps hp hi

theorem conditional_tail_table (ps : List Trial) (d : ℝ) :
    conditionalTail ps d =
      (countPMF ps).sum (fun c p => p *
        (if c.1 + c.2 = 0 then 0 else if d ≤ ratioPayoff c then 1 else 0)) /
      (1 - noData ps) := by
  exact DSelection.conditional_tail_table ps d

theorem count_generating_function (ps : List Trial) (u v : ℝ) :
    countEval ps (fun c => u ^ c.1 * v ^ c.2) =
      (ps.map (fun p => trialNull p + p.1 * u + p.2 * v)).prod := by
  exact DSelection.count_generating_function ps u v

theorem signed_count_step (p : Trial) (ps : List Trial) (f : ℕ → ℝ) :
    countEval (p :: ps) (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) =
      trialNull p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) +
      trialInfo p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2 + 1)) +
      trialDelta p * bernEval (ps.map trialInfo) (fun m => f (m + 1)) := by
  exact DSelection.signed_count_step p ps f

theorem finite_score_identity (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) :
    countEval ps (fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * f (c.1 + c.2)) =
      influenceSum ps r s f := by
  exact DSelection.finite_score_identity ps r s f

theorem sampled_mean_formula (ps : List Trial) :
    sampledMean ps =
      ((leaveOne ps).map (fun q => trialDelta q.1 *
        reciprocalCount (q.2.map trialInfo) 1)).sum / (1 - noData ps) := by
  exact DSelection.sampled_mean_formula ps

theorem informative_weight_sum (ps : List Trial) :
    ((leaveOne ps).map (fun q => trialInfo q.1 *
      reciprocalCount (q.2.map trialInfo) 1)).sum = 1 - noData ps := by
  exact DSelection.informative_weight_sum ps

theorem reciprocal_weights_positive (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 < reciprocalCount ps 1 ∧ 0 < reciprocalGap ps := by
  exact DSelection.reciprocal_weights_positive ps hp

theorem leave_one_out_difference (p q : ℝ) (ps : List ℝ) :
    reciprocalCount (q :: ps) 1 - reciprocalCount (p :: ps) 1 =
      (p - q) * reciprocalGap ps := by
  exact DSelection.leave_one_out_difference p q ps

theorem bernoulli_order_invariant (ps qs : List ℝ) (h : ps.Perm qs) (f : ℕ → ℝ) :
    bernEval ps f = bernEval qs f := by
  exact DSelection.bernoulli_order_invariant ps qs h f

theorem pairwise_bias_identity {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (hT : (∑ i, t i) ≠ 0) (hZ : (∑ i, t i * e i) ≠ 0) :
    (∑ i, t i * d i * e i) / (∑ i, t i * e i) -
      (∑ i, t i * d i) / (∑ i, t i) =
    (∑ i, ∑ j, t i * t j * (d i - d j) * (e i - e j)) /
      (2 * (∑ i, t i) * (∑ i, t i * e i)) := by
  exact DSelection.pairwise_bias_identity t d e hT hZ

theorem concordant_bias_nonnegative {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < ∑ i, t i) (hZ : 0 < ∑ i, t i * e i)
    (horder : ∀ i j, 0 ≤ (d i - d j) * (e i - e j)) :
    (∑ i, t i * d i) / (∑ i, t i) ≤
      (∑ i, t i * d i * e i) / (∑ i, t i * e i) := by
  exact DSelection.concordant_bias_nonnegative t d e ht hT hZ horder

theorem local_contrast_difference {a h b x y : ℝ}
    (hx : derived h b x + ancestral a h x ≠ 0)
    (hy : derived h b y + ancestral a h y ≠ 0) :
    localD a h b x - localD a h b y =
      2 * (a * b - h^2) * (x - y) /
        ((derived h b x + ancestral a h x) * (derived h b y + ancestral a h y)) := by
  exact DSelection.local_contrast_difference hx hy

theorem common_contrast_sample_mean (ps : List Trial) (d : ℝ)
    (hd : ∀ p ∈ ps, trialDelta p = d * trialInfo p) (hZ : 1 - noData ps ≠ 0) :
    sampledMean ps = d := by
  exact DSelection.common_contrast_sample_mean ps d hd hZ

theorem positional_difference (ps : List Trial) (i j : Slot ps) :
    slotE ps i - slotE ps j = (slotT ps i - slotT ps j) * slotK ps i j := by
  exact DSelection.positional_difference ps i j

theorem position_positive (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (i j : Slot ps) : 0 < slotE ps i ∧ 0 < slotK ps i j := by
  exact DSelection.position_positive ps valid i j

theorem position_total (ps : List Trial) :
    (∑ i, slotT ps i * slotE ps i) = 1 - noData ps := by
  exact DSelection.position_total ps

theorem position_mean (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    sampledMean ps = (∑ i, slotT ps i * slotD ps i * slotE ps i) /
      (∑ i, slotT ps i * slotE ps i) := by
  exact DSelection.position_mean ps valid

theorem position_count (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    expectedCountContrast ps = (∑ i, slotT ps i * slotD ps i) / (∑ i, slotT ps i) := by
  exact DSelection.position_count ps valid

theorem positional_bias (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (info : ∃ p ∈ ps, 0 < trialInfo p) :
    sampledMean ps - expectedCountContrast ps =
      (∑ i, ∑ j, slotT ps i * slotT ps j * (slotD ps i - slotD ps j) *
        ((slotT ps i - slotT ps j) * slotK ps i j)) /
      (2 * (∑ i, slotT ps i) * (1 - noData ps)) := by
  exact DSelection.positional_bias ps valid info

theorem two_locus_sample_mean (A B C D : ℝ) :
    sampledMean [(A, B), (C, D)] =
      ((A - B) * (1 - (C + D) / 2) + (C - D) * (1 - (A + B) / 2)) /
        ((A + B) + (C + D) - (A + B) * (C + D)) := by
  exact DSelection.two_locus_sample_mean A B C D

theorem biological_two_locus_formulas {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    expectedCountContrast (overdominantPair (7/10) z) = 13/4695 ∧
    1 - noData (overdominantPair (7/10) z) = z * (11268 - 1701 * z) / 16756 ∧
    sampledMean (overdominantPair (7/10) z) = (52 - 189 * z) / (18780 - 2835 * z) := by
  exact DSelection.biological_two_locus_formulas hz hz1

theorem biological_sign_reversal_iff {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < expectedCountContrast (overdominantPair (7/10) z) ∧
    (sampledMean (overdominantPair (7/10) z) < 0 ↔ 52/189 < z) := by
  exact DSelection.biological_sign_reversal_iff hz hz1

theorem interior_biological_sign_reversal :
    expectedCountContrast (overdominantPair (7/10) (9/10)) = 13/4695 ∧
    sampledMean (overdominantPair (7/10) (9/10)) = -1181/162285 ∧
    1 - noData (overdominantPair (7/10) (9/10)) = 876339/1675600 := by
  exact DSelection.interior_biological_sign_reversal

end DSelectionChallenge
