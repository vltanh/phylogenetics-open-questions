module

public import DSelection.Defs
public import DSelection.ProcessDefs
public import DSelection.PositionDefs
public import DSelection.LinkedDefs
public import DSelection.BoundsDefs

@[expose] public section
namespace DSelectionChallenge
open DSelection Finset

theorem avg_reweight {S : Type*} [Fintype S] (p w f : S → ℝ) :
    avg (reweight p w) f = avg p (fun x => w x * f x) / avg p w := by
  sorry

theorem reweight_law {S : Type*} [Fintype S] (p w : S → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    Law (reweight p w) := by
  sorry

theorem general_reweight {S : Type*} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q)
    (supp : ∀ y, p y = 0 → q y = 0) :
    (∀ y, 0 ≤ q y / p y) ∧ avg p (fun y => q y / p y) = 1 ∧
      reweight p (fun y => q y / p y) = q := by
  sorry

theorem any_joint_laws {S : Type*} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) :
    ∃ b w t : S → ℝ, Law b ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ t x) ∧ avg b w = 1 ∧
      avg b t = 1 ∧ reweight b w = p ∧ reweight b t = q := by
  sorry

theorem marginal_viability {H : Type*} [Fintype H] (p : H → ℝ) (W : H → H → ℝ) :
    diploidMarginal p W = reweight p (fun y => avg p (W y)) := by
  sorry

theorem additive_viability {H : Type*} [Fintype H] (p u : H → ℝ) (hp : Law p)
    (mean : avg p u = 0) :
    diploidMarginal p (fun y t => 1 + u y + u t) = reweight p (fun y => 1 + u y) := by
  sorry

theorem selected_change {S : Type*} [Fintype S] (p w f : S → ℝ) (h : 0 < avg p w) :
    avg (reweight p w) f - avg p f = covar p w f / avg p w := by
  sorry

theorem offspring_choices {H : Type*} [Fintype H] (n : ℕ) (p w : H → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    let P := fun a : Fin n → H => ∏ i, p (a i)
    let W := fun a : Fin n → H => ∏ i, w (a i)
    Law P ∧ (∀ a, 0 ≤ W a) ∧ avg P W = (avg p w)^n ∧ 0 < avg P W ∧
      ∀ a, reweight P W a = ∏ i, reweight p w (a i) := by
  sorry

theorem transition_law {S : Type*} [Fintype S] (s : Stage S) (hs : s.valid) (x : S)
    (on : Bool) : Law (s.row on x) := by
  sorry

theorem history_law {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (on : Bool) (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ value on ss f x ∧ value on ss (fun _ => 1) x = 1 := by
  sorry

theorem history_center {S : Type*} [Fintype S] (on : Bool) (ss : List (Stage S))
    (f g : S → ℝ) (c : ℝ) (x : S) :
    value on ss (fun y => f y - c * g y) x = value on ss f x - c * value on ss g x := by
  sorry

theorem payoff_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (f : S → ℝ) (x : S) :
    value true ss f x - value false ss f x = response ss f x := by
  sorry

theorem ratio_response {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (u v : S → ℝ) (x : S) (h0 : 0 < value false ss v x) (h1 : 0 < value true ss v x) :
    ratio true ss u v x - ratio false ss u v x =
      response ss (fun y => u y - ratio false ss u v x * v y) x / value true ss v x := by
  sorry

theorem conditioning_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (C : S → PatternCounts) (f : ℝ → ℝ)
    (x : S) (a : 0 < value false ss (observed ∘ C) x)
    (b : 0 < value true ss (observed ∘ C) x) :
    let r := ratio false ss (report f ∘ C) (observed ∘ C) x
    ratio true ss (report f ∘ C) (observed ∘ C) x - r =
      response ss (fun y => observed (C y) * (f (ratioPayoff (C y)) - r)) x /
        value true ss (observed ∘ C) x := by
  sorry

theorem centered_comparison {S : Type*} [Fintype S] (p q u v : S → ℝ)
    (a : 0 < avg p v) (b : 0 < avg q v) :
    avg q u / avg q v - avg p u / avg p v =
      (∑ x, ∑ y, p x * q y * (u y * v x - u x * v y)) / (avg p v * avg q v) := by
  sorry

theorem terminal_response {S : Type*} [Fintype S] (p q : S → ℝ)
    (C : S → PatternCounts) (f : ℝ → ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg q (observed ∘ C)) :
    conditional q C f - conditional p C f =
      (∑ x, ∑ y, p x * q y * observed (C x) * observed (C y) *
        (f (ratioPayoff (C y)) - f (ratioPayoff (C x)))) /
        (avg p (observed ∘ C) * avg q (observed ∘ C)) := by
  sorry

theorem upper_set_test {S : Type*} [Fintype S] (R : S → S → Prop) (p w g : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w)
    (pos : 0 < avg p w) (gain : 0 ≤ avg p (fun x => w x * g x)) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧
      0 < avg p u ∧ 0 ≤ avg p (fun x => u x * g x) := by
  sorry

theorem fitness_threshold {S : Type*} [Fintype S] (R : S → S → Prop) (p w f : S → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (inc : Increasing R w) (pos : 0 < avg p w) :
    ∃ u : S → ℝ, Increasing R u ∧ (∀ y, u y = 0 ∨ u y = 1) ∧ 0 < avg p u ∧
      avg (reweight p w) f ≤ avg (reweight p u) f := by
  sorry

theorem threshold_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s) (f : S → ℝ) :
    ∃ ts, cutVersion R ss ts ∧ ∀ x, value true ss f x ≤ value true ts f x := by
  sorry

theorem history_zero {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (hz : value true ss v x = 0) :
    value true ss u x = 0 := by
  sorry

theorem threshold_ratio {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hu : ∀ x, v x = 0 → u x = 0) (x : S) (r : ℝ) :
    (∃ ts, ts.map Stage.base = ss.map Stage.base ∧ (∀ s ∈ ts, upgrades R s) ∧
      0 < value true ts v x ∧ r < ratio true ts u v x) ↔
    (∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧ r < ratio true ts u v x) := by
  sorry

theorem finite_policies {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) :
    ∃ L : Finset (List (Stage S)), ∀ ts, ts ∈ L ↔ cutVersion R ss ts := by
  sorry

theorem optimal_policy {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (ss : List (Stage S)) (ok : ∀ s ∈ ss, upgrades R s)
    (u v : S → ℝ) (hv : ∀ x, 0 ≤ v x) (hu : ∀ x, v x = 0 → u x = 0)
    (x : S) (pos : 0 < value true ss v x) :
    ∃ ts, cutVersion R ss ts ∧ 0 < value true ts v x ∧
      ∀ ws, ws.map Stage.base = ss.map Stage.base → (∀ s ∈ ws, upgrades R s) →
        0 < value true ws v x → ratio true ws u v x ≤ ratio true ts u v x := by
  sorry

theorem more_derived {I : Type*} [Fintype I] (x y y' z : I → Bool)
    (inc : alleleOrder y y') :
    (patterns x y z).1 ≤ (patterns x y' z).1 ∧ (patterns x y' z).2 ≤ (patterns x y z).2 := by
  sorry

theorem ratio_bounds (c : PatternCounts) : -1 ≤ ratioPayoff c ∧ ratioPayoff c ≤ 1 := by
  sorry

theorem ratio_monotone (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (hc : c.1 + c.2 ≠ 0) (hd : d.1 + d.2 ≠ 0) :
    ratioPayoff c ≤ ratioPayoff d := by
  sorry

theorem centered_order (c d : PatternCounts) (aa : c.1 ≤ d.1) (bb : d.2 ≤ c.2)
    (f : ℝ → ℝ) (hf : Monotone f) (r : ℝ) (lo : f (-1) ≤ r) (hi : r ≤ f 1) :
    report f c - r * observed c ≤ report f d - r * observed d := by
  sorry

theorem conditional_monotone {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C f ≤ conditional p D f := by
  sorry

theorem directional_response {I S : Type*} [Fintype I] [Fintype S] (p : S → ℝ) (hp : Law p)
    (x y y' z : S → I → Bool) (inc : ∀ s, alleleOrder (y s) (y' s))
    (f : ℝ → ℝ) (hf : Monotone f)
    (a : 0 < avg p (fun s => observed (patterns (x s) (y s) (z s))))
    (b : 0 < avg p (fun s => observed (patterns (x s) (y' s) (z s)))) :
    conditional p (fun s => patterns (x s) (y s) (z s)) f ≤
      conditional p (fun s => patterns (x s) (y' s) (z s)) f := by
  sorry

theorem ratio_uninformative (c : PatternCounts) (h : c.1 + c.2 = 0) :
    ratioPayoff c = 0 := by
  sorry

theorem conditional_tail_order {S : Type*} [Fintype S] (p : S → ℝ) (hp : Law p)
    (C D : S → PatternCounts) (aa : ∀ x, (C x).1 ≤ (D x).1)
    (bb : ∀ x, (D x).2 ≤ (C x).2) (r : ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg p (observed ∘ D)) :
    conditional p C (fun t => if r ≤ t then 1 else 0) ≤
      conditional p D (fun t => if r ≤ t then 1 else 0) := by
  sorry

theorem shares (c : PatternCounts) :
    plusShare c + minusShare c = observed c ∧
    report id c = 2 * plusShare c - observed c := by
  sorry

theorem panel_bound {S : Type*} [Fintype S] (n : ℕ) (a b Z r : ℝ)
    (p : S → ℝ) (C : S → PatternCounts) (h : panelMoments n a b Z r p C)
    (pos : 0 < Z) :
    feasible n a b Z r ∧ conditional p C id = 2*r/Z - 1 := by
  sorry

theorem sharp_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (h : feasible n a b Z r) :
    panelMoments n a b Z r (endpointMass n a b Z r) (endpoints n) := by
  sorry

theorem attainable_panel (n : ℕ) (size : 1 ≤ n) (a b Z r : ℝ) (pos : 0 < Z) :
    (∃ p : Fin 5 → ℝ, ∃ C : Fin 5 → PatternCounts, panelMoments n a b Z r p C) ↔
      feasible n a b Z r := by
  sorry

theorem antisymmetric_average {H : Type*} [Fintype H] (p w : H → ℝ) (g : H → H → ℝ)
    (anti : ∀ x y, g y x = -g x y) :
    paired p (reweight p w) g =
      paired p p (fun x y => (w y - w x) * g x y) / (2 * avg p w) := by
  sorry

theorem tally_bound {I : Type*} [Fintype I] (x y z : I → Bool) :
    tally x y z + tally y x z ≤ ∑ i, if z i then 1 else 0 := by
  sorry

theorem tally_difference {I : Type*} [Fintype I] (x y z : I → Bool) :
    (tally x y z : ℝ) - tally y x z =
      ∑ i, if z i then (if y i then (1:ℝ) else 0) - (if x i then 1 else 0) else 0 := by
  sorry

theorem zero_tally_order {I : Type*} [Fintype I] (x y z : I → Bool)
    (all : ∀ i, z i = true) (h : tally y x z = 0) : alleleOrder x y := by
  sorry

theorem score_antisymmetric {I : Type*} [Fintype I] (x y z : I → Bool) :
    ratioPayoff (patterns y x z) = -ratioPayoff (patterns x y z) := by
  sorry

theorem full_mask_pair {I H : Type*} [Fintype I] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (z : I → Bool) (all : ∀ i, z i = true) (w : H → ℝ)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y) (x y : H) :
    0 ≤ (w y - w x) * ratioPayoff (patterns (Y x) (Y y) z) := by
  sorry

theorem paired_marginal {I H : Type*} [Fintype I] [Fintype H] (Y : H → I → Bool)
    (p q : H → ℝ) (hp : Law p) (hq : Law q) (z : I → Bool) :
    paired p q (fun x y => (tally (Y x) (Y y) z : ℝ) - tally (Y y) (Y x) z) =
      ∑ i, if z i then avg q (fun y => if Y y i then 1 else 0) -
        avg p (fun x => if Y x i then 1 else 0) else 0 := by
  sorry

theorem one_active {I : Type*} [Fintype I] (x y z : I → Bool)
    (few : (∑ i, if z i then (1:ℕ) else 0) ≤ 1) :
    ratioPayoff (patterns x y z) = (tally x y z : ℝ) - tally y x z := by
  sorry

theorem short_panel {I H : Type*} [Fintype I] [Fintype H] (small : Fintype.card I ≤ 2)
    (Y : H → I → Bool) (p w : H → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w)
    (inc : ∀ x y, alleleOrder (Y x) (Y y) → w x ≤ w y)
    (marg : ∀ i, avg p (fun x => if Y x i then 1 else 0) ≤
      avg (reweight p w) (fun y => if Y y i then 1 else 0)) (z : I → Bool) :
    0 ≤ paired p (reweight p w) (fun x y => ratioPayoff (patterns (Y x) (Y y) z)) := by
  sorry

theorem viability_positive (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (x y : Fin 3 → Bool) :
    0 < viability e x y := by
  sorry

theorem viability_increasing (e : ℝ) (lo : 0 < e) (x x' y : Fin 3 → Bool)
    (inc : alleleOrder x x') (ne : x ≠ x') :
    viability e x y < viability e x' y := by
  sorry

theorem linked_law (e : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) :
    Law linkedBase ∧ Law (linkedLaw e) ∧
    diploidMarginal linkedBase (linkedViability e) = linkedLaw e ∧
    reweight linkedBase (linkedFitness e) = linkedLaw e := by
  sorry

theorem linked_marginal (e : ℝ) (i : Fin 3) :
    avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0) -
      avg linkedBase (fun x => if linkedGenome x i then 1 else 0) =
      if i = 2 then 3*e/8 else e/16 := by
  sorry

theorem linked_identities (e r : ℝ) :
    linkedPay e r (fun c => (c.1:ℝ) - c.2) = e * (1 + 3*r)/8 ∧
    linkedPay e r (fun c => (c.1:ℝ) + c.2) = (12 + 6*r + e*(1 - 3*r))/16 ∧
    linkedPay e r observed = (9-e)/16 ∧
    linkedPay e r ratioPayoff = e*(17*r-1)/64 := by
  sorry

theorem linked_response (e r : ℝ) (lo : 0 ≤ e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    0 < linkedPay e r observed ∧
    linkedPopulation e r = 2*e*(1 + 3*r)/(12 + 6*r + e*(1-3*r)) ∧
    linkedMean e r = e*(17*r-1)/(4*(9-e)) := by
  sorry

theorem linked_reversal (e r : ℝ) (lo : 0 < e) (hi : e < 5/24) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    (∀ i, avg linkedBase (fun x => if linkedGenome x i then 1 else 0) <
      avg (linkedLaw e) (fun y => if linkedGenome y i then 1 else 0)) ∧
    linkedPopulation 0 r = 0 ∧ linkedMean 0 r = 0 ∧ 0 < linkedPopulation e r ∧
    (linkedMean e r < 0 ↔ r < 1/17) := by
  sorry

theorem diploid_frequency (x a h b : ℝ) :
    diploidMarginal (fun t : Bool => if t then x else 1-x)
      (fun i j => if i then (if j then b else h) else (if j then h else a)) true =
    selected a h b x := by
  sorry

theorem scale_invariance (x a h b c : ℝ) (pos : 0 < c) :
    selected (c*a) (c*h) (c*b) x = selected a h b x := by
  sorry

theorem pattern_factorization {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    abba a h b x z = exposure a h b x z * derived h b x ∧
    baba a h b x z = exposure a h b x z * ancestral a h x := by
  sorry

theorem local_contrast {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    contrast (abba a h b x z) (baba a h b x z) = localD a h b x := by
  sorry

theorem ordered_pair_sign {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    abba a h b x z - baba a h b x z = z*(selected a h b x-x) ∧
    (0 < localD a h b x ↔ x < selected a h b x) := by
  sorry

theorem finite_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x t : ι → ℝ) :
    contrast (∑ i ∈ s, t i * derived h b (x i))
      (∑ i ∈ s, t i * ancestral a h (x i)) =
    momentD a h b (∑ i ∈ s, t i * (1 - x i)) (∑ i ∈ s, t i * x i) := by
  sorry

theorem physical_spectrum_reduction {ι : Type*} (s : Finset ι) (a h b : ℝ)
    (x z w : ι → ℝ) (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    contrast (∑ i ∈ s, w i * abba a h b (x i) (z i))
      (∑ i ∈ s, w i * baba a h b (x i) (z i)) =
    momentD a h b
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * (1 - x i))
      (∑ i ∈ s, (w i * exposure a h b (x i) (z i)) * x i) := by
  sorry

theorem spectrum_moments_pos {ι : Type*} (s : Finset ι) (x t : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i ∧ x i < 1) (ht : ∀ i ∈ s, 0 ≤ t i)
    (he : ∃ i ∈ s, 0 < t i) :
    0 < (∑ i ∈ s, t i * (1 - x i)) ∧ 0 < (∑ i ∈ s, t i * x i) := by
  sorry

theorem moments_realized {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    0 < V / (U + V) ∧ V / (U + V) < 1 ∧
      (U + V) * (1 - V / (U + V)) = U ∧ (U + V) * (V / (U + V)) = V := by
  sorry

theorem moment_to_locus {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V = localD a h b (V / (U + V)) := by
  sorry

theorem endpoint_gaps {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) :
    momentD a h b U V - leftEnd a h =
      2 * (a * b - h^2) * V / (((h + a) * U + (b + h) * V) * (h + a)) ∧
    rightEnd h b - momentD a h b U V =
      2 * (a * b - h^2) * U / ((b + h) * ((h + a) * U + (b + h) * V)) := by
  sorry

theorem bounds_increasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : h^2 < a * b) :
    leftEnd a h < momentD a h b U V ∧ momentD a h b U V < rightEnd h b := by
  sorry

theorem bounds_decreasing {a h b U V : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hU : 0 < U) (hV : 0 < V) (hdet : a * b < h^2) :
    rightEnd h b < momentD a h b U V ∧ momentD a h b U V < leftEnd a h := by
  sorry

theorem interpolate_endpoints {a h b θ : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    let U := (1 - θ) / (h + a)
    let V := θ / (b + h)
    0 < U ∧ 0 < V ∧ momentD a h b U V = (1 - θ) * leftEnd a h + θ * rightEnd h b := by
  sorry

theorem interval_witness {a h b d : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (between : (leftEnd a h < d ∧ d < rightEnd h b) ∨
      (rightEnd h b < d ∧ d < leftEnd a h)) :
    ∃ x, 0 < x ∧ x < 1 ∧ contrast (abba a h b x 1) (baba a h b x 1) = d := by
  sorry

theorem spectrum_independent_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = leftEnd a h) ↔ h^2 = a * b := by
  sorry

theorem constant_spectrum_iff {a h b : ℝ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b) :
    (∃ c : ℝ, ∀ U V : ℝ, 0 < U → 0 < V → momentD a h b U V = c) ↔ h^2 = a * b := by
  sorry

theorem inverse_odds_correction {a h b x z : ℝ} (hw : meanFitness a h b x ≠ 0) :
    ancestral a h x * abba a h b x z - derived h b x * baba a h b x z = 0 := by
  sorry

theorem finite_correction {ι : Type*} (s : Finset ι) (a h b : ℝ) (x z w : ι → ℝ)
    (hw : ∀ i ∈ s, meanFitness a h b (x i) ≠ 0) :
    (∑ i ∈ s, w i * (ancestral a h (x i) * abba a h b (x i) (z i) -
      derived h b (x i) * baba a h b (x i) (z i))) = 0 := by
  sorry

theorem multiplicative_selection {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    selected 1 r (r^2) x = oddsTilt r x := by
  sorry

theorem tilt_composition {r s x : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) : oddsTilt r (oddsTilt s x) = oddsTilt (r * s) x := by
  sorry

theorem cumulative_selection_formula {rs : List ℝ} (hrs : ∀ r ∈ rs, 0 < r)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    cumulativeSelection rs x = oddsTilt rs.prod x := by
  sorry

theorem tilt_pattern_ratio {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hx1 : x < 1) :
    tiltAbba r x z = r * tiltBaba r x z := by
  sorry

theorem dose_contrast {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    contrast A B = doseD r := by
  sorry

theorem finite_dose_ratio {ι : Type*} (s : Finset ι) (r : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ s, A i = r * B i) :
    (∑ i ∈ s, w i * A i) = r * (∑ i ∈ s, w i * B i) := by
  sorry

theorem two_sided_ratio {r s x z : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : 0 < x) (hx1 : x < 1) :
    r * twoSidedAbba r s x z = s * twoSidedBaba r s x z := by
  sorry

theorem two_sided_contrast {r s A B : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hA : 0 < A) (hB : 0 < B) (hAB : r * A = s * B) :
    contrast A B = (s - r) / (s + r) := by
  sorry

theorem finite_two_sided_ratio {ι : Type*} (q : Finset ι) (r s : ℝ) (A B w : ι → ℝ)
    (hAB : ∀ i ∈ q, r * A i = s * B i) :
    r * (∑ i ∈ q, w i * A i) = s * (∑ i ∈ q, w i * B i) := by
  sorry

theorem every_interior_contrast {d : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    0 < (1 + d) / (1 - d) ∧ doseD ((1 + d) / (1 - d)) = d := by
  sorry

theorem attainable_dose {d : ℝ} (lo : -1 < d) (hi : d < 1) :
    ∃ r, 0 < r ∧ contrast (tiltAbba r (1/2) 1) (tiltBaba r (1/2) 1) = d := by
  sorry

theorem informative_probability {r A B : ℝ} (hr : 0 < r) (hB : 0 < B) (hA : A = r * B) :
    A / (A + B) = r / (1 + r) := by
  sorry

theorem word_mass_formula (p : ℝ) (xs : List Bool) :
    wordMass p xs = p ^ xs.count true * (1 - p) ^ xs.count false := by
  sorry

theorem ordered_odds {r x z : ℝ} (hr : 0 < r) (hx : 0 < x) (hi : x < 1) (hz : 0 < z) :
    tiltAbba r x z / (tiltAbba r x z + tiltBaba r x z) = r / (1+r) := by
  sorry

theorem pair_pattern_difference {a b c d K x z : ℝ}
    (hw1 : meanFitness a 1 b x ≠ 0) (hw2 : meanFitness c 1 d x ≠ 0) :
    pairAbba a b c d x z - K * pairBaba a b c d x z =
      pairExposure a b c d x z * pairPolynomial a b c d K x := by
  sorry

theorem two_sister_three_point_iff {a b c d K : ℝ} (hc : 0 < c) :
    (pairPolynomial a b c d K (1/4) = 0 ∧
      pairPolynomial a b c d K (1/2) = 0 ∧ pairPolynomial a b c d K (3/4) = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  sorry

theorem two_sister_all_frequencies_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  sorry

theorem two_sister_interior_iff {a b c d K : ℝ} (hc : 0 < c) :
    (∀ x : ℝ, 0 < x → x < 1 → pairPolynomial a b c d K x = 0) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  sorry

theorem pair_pattern_ratio_iff {a b c d K x z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hx1 : x < 1) (hz : 0 < z) :
    (pairAbba a b c d x z = K * pairBaba a b c d x z) ↔
      pairPolynomial a b c d K x = 0 := by
  sorry

theorem two_sister_universal_iff {a b c d K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ x : ℝ, 0 < x → x < 1 → pairAbba a b c d x 1 = K * pairBaba a b c d x 1) ↔
    ((K = 1 ∧ a = c ∧ b = d) ∨ (a*b = 1 ∧ c*d = 1 ∧ a = K*c)) := by
  sorry

theorem selection_trial_valid {a h b x z : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hb : 0 < b) (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    validTrial (abba a h b x z, baba a h b x z) := by
  sorry

theorem count_table_exact (ps : List Trial) (f : PatternCounts → ℝ) :
    (countPMF ps).sum (fun c p => p * f c) = countEval ps f := by
  sorry

theorem count_experiment_normalized (ps : List Trial) (r : ℝ) :
    countEval ps (fun _ => r) = r := by
  sorry

theorem count_experiment_nonnegative (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (f : PatternCounts → ℝ) (hf : ∀ c, 0 ≤ f c) :
    0 ≤ countEval ps f := by
  sorry

theorem count_total_bernoulli (ps : List Trial) (f : ℕ → ℝ) :
    countEval ps (fun c => f (c.1 + c.2)) = bernEval (ps.map trialInfo) f := by
  sorry

theorem all_uninformative_probability (ps : List Trial) :
    countEval ps (fun c => if c.1 + c.2 = 0 then 1 else 0) = noData ps := by
  sorry

theorem nonempty_conditioning_positive (ps : List Trial)
    (hp : ∀ p ∈ ps, validTrial p) (hi : ∃ p ∈ ps, 0 < trialInfo p) :
    0 < 1 - noData ps := by
  sorry

theorem conditional_tail_table (ps : List Trial) (d : ℝ) :
    conditionalTail ps d =
      (countPMF ps).sum (fun c p => p *
        (if c.1 + c.2 = 0 then 0 else if d ≤ ratioPayoff c then 1 else 0)) /
      (1 - noData ps) := by
  sorry

theorem count_generating_function (ps : List Trial) (u v : ℝ) :
    countEval ps (fun c => u ^ c.1 * v ^ c.2) =
      (ps.map (fun p => trialNull p + p.1 * u + p.2 * v)).prod := by
  sorry

theorem signed_count_step (p : Trial) (ps : List Trial) (f : ℕ → ℝ) :
    countEval (p :: ps) (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) =
      trialNull p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2)) +
      trialInfo p * countEval ps
        (fun c => ((c.1 : ℝ) - (c.2 : ℝ)) * f (c.1 + c.2 + 1)) +
      trialDelta p * bernEval (ps.map trialInfo) (fun m => f (m + 1)) := by
  sorry

theorem finite_score_identity (ps : List Trial) (r s : ℝ) (f : ℕ → ℝ) :
    countEval ps (fun c => (r * (c.1 : ℝ) + s * (c.2 : ℝ)) * f (c.1 + c.2)) =
      influenceSum ps r s f := by
  sorry

theorem sampled_mean_formula (ps : List Trial) :
    sampledMean ps =
      ((leaveOne ps).map (fun q => trialDelta q.1 *
        reciprocalCount (q.2.map trialInfo) 1)).sum / (1 - noData ps) := by
  sorry

theorem informative_weight_sum (ps : List Trial) :
    ((leaveOne ps).map (fun q => trialInfo q.1 *
      reciprocalCount (q.2.map trialInfo) 1)).sum = 1 - noData ps := by
  sorry

theorem reciprocal_weights_positive (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 < reciprocalCount ps 1 ∧ 0 < reciprocalGap ps := by
  sorry

theorem leave_one_out_difference (p q : ℝ) (ps : List ℝ) :
    reciprocalCount (q :: ps) 1 - reciprocalCount (p :: ps) 1 =
      (p - q) * reciprocalGap ps := by
  sorry

theorem bernoulli_order_invariant (ps qs : List ℝ) (h : ps.Perm qs) (f : ℕ → ℝ) :
    bernEval ps f = bernEval qs f := by
  sorry

theorem pairwise_bias_identity {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (hT : (∑ i, t i) ≠ 0) (hZ : (∑ i, t i * e i) ≠ 0) :
    (∑ i, t i * d i * e i) / (∑ i, t i * e i) -
      (∑ i, t i * d i) / (∑ i, t i) =
    (∑ i, ∑ j, t i * t j * (d i - d j) * (e i - e j)) /
      (2 * (∑ i, t i) * (∑ i, t i * e i)) := by
  sorry

theorem concordant_bias_nonnegative {ι : Type} [Fintype ι] (t d e : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < ∑ i, t i) (hZ : 0 < ∑ i, t i * e i)
    (horder : ∀ i j, 0 ≤ (d i - d j) * (e i - e j)) :
    (∑ i, t i * d i) / (∑ i, t i) ≤
      (∑ i, t i * d i * e i) / (∑ i, t i * e i) := by
  sorry

theorem local_contrast_difference {a h b x y : ℝ}
    (hx : derived h b x + ancestral a h x ≠ 0)
    (hy : derived h b y + ancestral a h y ≠ 0) :
    localD a h b x - localD a h b y =
      2 * (a * b - h^2) * (x - y) /
        ((derived h b x + ancestral a h x) * (derived h b y + ancestral a h y)) := by
  sorry

theorem common_contrast_sample_mean (ps : List Trial) (d : ℝ)
    (hd : ∀ p ∈ ps, trialDelta p = d * trialInfo p) (hZ : 1 - noData ps ≠ 0) :
    sampledMean ps = d := by
  sorry

theorem positional_difference (ps : List Trial) (i j : Slot ps) :
    slotE ps i - slotE ps j = (slotT ps i - slotT ps j) * slotK ps i j := by
  sorry

theorem position_positive (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (i j : Slot ps) : 0 < slotE ps i ∧ 0 < slotK ps i j := by
  sorry

theorem position_total (ps : List Trial) :
    (∑ i, slotT ps i * slotE ps i) = 1 - noData ps := by
  sorry

theorem position_mean (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    sampledMean ps = (∑ i, slotT ps i * slotD ps i * slotE ps i) /
      (∑ i, slotT ps i * slotE ps i) := by
  sorry

theorem position_count (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p) :
    expectedCountContrast ps = (∑ i, slotT ps i * slotD ps i) / (∑ i, slotT ps i) := by
  sorry

theorem positional_bias (ps : List Trial) (valid : ∀ p ∈ ps, validTrial p)
    (info : ∃ p ∈ ps, 0 < trialInfo p) :
    sampledMean ps - expectedCountContrast ps =
      (∑ i, ∑ j, slotT ps i * slotT ps j * (slotD ps i - slotD ps j) *
        ((slotT ps i - slotT ps j) * slotK ps i j)) /
      (2 * (∑ i, slotT ps i) * (1 - noData ps)) := by
  sorry

theorem two_locus_sample_mean (A B C D : ℝ) :
    sampledMean [(A, B), (C, D)] =
      ((A - B) * (1 - (C + D) / 2) + (C - D) * (1 - (A + B) / 2)) /
        ((A + B) + (C + D) - (A + B) * (C + D)) := by
  sorry

theorem biological_two_locus_formulas {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    expectedCountContrast (overdominantPair (7/10) z) = 13/4695 ∧
    1 - noData (overdominantPair (7/10) z) = z * (11268 - 1701 * z) / 16756 ∧
    sampledMean (overdominantPair (7/10) z) = (52 - 189 * z) / (18780 - 2835 * z) := by
  sorry

theorem biological_sign_reversal_iff {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < expectedCountContrast (overdominantPair (7/10) z) ∧
    (sampledMean (overdominantPair (7/10) z) < 0 ↔ 52/189 < z) := by
  sorry

theorem interior_biological_sign_reversal :
    expectedCountContrast (overdominantPair (7/10) (9/10)) = 13/4695 ∧
    sampledMean (overdominantPair (7/10) (9/10)) = -1181/162285 ∧
    1 - noData (overdominantPair (7/10) (9/10)) = 876339/1675600 := by
  sorry

end DSelectionChallenge
