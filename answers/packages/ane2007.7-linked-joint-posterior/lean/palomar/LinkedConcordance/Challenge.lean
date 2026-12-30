module

public import LinkedConcordance.ErrorDefs
public import LinkedConcordance.PairDefs
public import LinkedConcordance.ForestDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LinkedConcordanceChallenge
open LinkedConcordance
open MeasureTheory Filter Topology
open scoped BigOperators

theorem valid_start {n m p : ℕ}
    (label : Samples n → Fin p) (hm : 0 < m) :
    (start label m).Valid := by
  sorry

theorem chromosome_bound {n m p : ℕ} {s : State n m p}
    (hs : s.Valid) : s.chromosomes.card ≤ n * m := by
  sorry

theorem valid_merge {n m p : ℕ} {s : State n m p} {b c : Chromosome n m p}
    (hs : s.Valid) (hb : b ∈ s.chromosomes) (hc : c ∈ s.chromosomes)
    (hne : b ≠ c) :
    (s.merge b c).Valid ∧ (s.merge b c).chromosomes.card < s.chromosomes.card ∧
      ∀ l, s.recorded l ⊆ (s.merge b c).recorded l := by
  sorry

theorem valid_split {n m p : ℕ} {s : State n m p} {b : Chromosome n m p}
    (hs : s.Valid) (hb : b ∈ s.chromosomes) (cut : Loci m)
    (hl : (b.left cut).carries) (hr : (b.right cut).carries) :
    (s.split b cut).Valid := by
  sorry

theorem valid_boundary {n m p : ℕ} {s : State n m p}
    (hs : s.Valid) (φ : Fin p → Fin p) :
    (s.relabel φ).Valid ∧ (s.relabel φ).chromosomes.card = s.chromosomes.card := by
  sorry

theorem start_records {n p : ℕ}
    (label : Samples n → Fin p) (m : ℕ) :
    (start label m).traces := by
  sorry

theorem boundary_records {n m p : ℕ}
    (u : World n m p) (ht : u.val.traces) (φ : Fin p → Fin p) :
    (u.val.relabel φ).traces := by
  sorry

theorem event_records {n m p : ℕ}
    (u : World n m p) (ht : u.val.traces)
    (a : Event n m p) (ha : allowed u a) :
    (nextState u.val a).traces := by
  sorry

theorem terminal_tree {n m p : ℕ}
    (u : World n m p) (ht : u.val.traces) (he : terminal u)
    (l : Loci m) : LocalTree (u.val.recorded l) := by
  sorry

theorem rank_transient {V : Type*} [Fintype V] [DecidableEq V]
    (p : Matrix V V ℝ) (hp : substochastic p) (rank : V → ℕ)
    (hdecrease : ∀ i, (∑ j, p i j) < 1 ∨ ∃ j, 0 < p i j ∧ rank j < rank i) :
    ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ i, ∑ j, (p ^ b) i j ≤ r := by
  sorry

theorem solution_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Matrix V V ℝ) (hp : substochastic p)
    (htransient : ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ i, ∑ j, (p ^ b) i j ≤ r)
    (f : V → ℝ) (hf : ∀ i, ∑ j, p i j * f j ≤ f i) (i : V) : 0 ≤ f i := by
  sorry

theorem root_system_unique {U : Type*} [Fintype U] [DecidableEq U]
    (p : Matrix U U ℝ) (exit : U → ℝ) (hp : substochastic p)
    (htransient : ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧
      ∀ i, ∑ j, (p ^ b) i j ≤ r) :
    ∃! f : U → ℝ, ∀ i, f i = exit i + ∑ j, p i j * f j := by
  sorry

theorem root_remainder {V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}
    (hp : substochastic p) (ht : Transient p)
    (g : V → ℝ) (i : V) (b : ℕ) :
    solve p g i - ∑ j ∈ Finset.range b, (p ^ j).mulVec g i =
      (p ^ b).mulVec (solve p g) i := by
  sorry

theorem absorption_series {V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}
    (hp : substochastic p) (ht : Transient p)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) (i : V) :
    HasSum (fun j : ℕ => (p ^ j).mulVec g i) (solve p g i) := by
  sorry

theorem parity_on_branches {n k b : ℕ}
    (descendants : Fin k → Fin b → Finset (Samples n))
    (a : Mask n k) (root : Fin k → Sign) (edge : Fin k → Fin b → Sign)
    (y : Pattern n k)
    (hy : ∀ j i, sign (y j i) =
      sign (root j) * ∏ e : Fin b, if i ∈ descendants j e then sign (edge j e) else 1) :
    character a y =
      (∏ j, sign (root j) ^ (a j).card) *
        ∏ j, ∏ e : Fin b,
          if (descendants j e ∩ a j).card % 2 = 1 then sign (edge j e) else 1 := by
  sorry

theorem fair_char {n k : ℕ}
    (a : Mask n k) :
    ∑ y, fair y * character a y = if evenMask a then 1 else 0 := by
  sorry

theorem mutation_char {n k : ℕ}
    (j : Fin k) (s : Finset (Samples n)) (a : Mask n k) :
    1 - character a (mutationMark j s) =
      2 * (if (s ∩ a j).card % 2 = 1 then 1 else 0) := by
  sorry

theorem paired_mutation {n k : ℕ}
    (j j' : Fin k) (s : Finset (Samples n)) (a : Mask n k) :
    1 - character a (doubleMark j j' s) =
      if (s ∩ a j).card % 2 = (s ∩ a j').card % 2 then 0 else 2 := by
  sorry

theorem full_mass {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (c : Chain V n k) (z : V × Pattern n k) :
    ∑ w, c.full z w = ∑ v, c.graph z.1 v := by
  sorry

theorem spectral_formula {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (c : Chain V n k) (a : Mask n k) (u v : V) :
    c.spectral a u v = c.graph u v -
      (if u = v then ∑ d, c.flip u d * (1 - character a d) else 0) := by
  sorry

theorem transform_step {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (c : Chain V n k) (a : Mask n k) (f : Distribution V n k) :
    transform (c.full.mulVec f) a = (c.spectral a).mulVec (transform f a) := by
  sorry

theorem flow_mass {n m p k : ℕ} (r : Rates m p k)
    (u : World n m p) :
    ∑ v, r.flow u v = r.out u := by
  sorry

theorem finite_budget {m p k : ℕ} (r : Rates m p k)
    (n : ℕ) : ∃ L : ℝ, r.Budget n L := by
  sorry

theorem build_chain {n m p k : ℕ} (r : Rates m p k)
    {L : ℝ} (h : r.Budget n L) (last : Bool) :
    ∃ c : Chain (World n m p) n k, r.matches L last c := by
  sorry

theorem build_epoch {n m p k : ℕ} (r : Rates m p k)
    {L : ℝ} (h : r.Budget n L) (d : Duration) (φ : Fin p → Fin p) :
    ∃ e : Epoch (World n m p) n k, r.matches L false e.chain ∧ e.duration = d ∧
      ∀ u, (e.relabel u).val = u.val.relabel φ := by
  sorry

theorem build_root {n m p k : ℕ} (r : Rates m p k)
    {L : ℝ} (h : r.Budget n L) (hp : ∀ i j, 0 < r.coal i j) :
    ∃ z : Root (World n m p) (Clades n m) n k, r.matches L true z.chain ∧
      z.terminal = terminal ∧ ∀ u, z.mark u = u.val.recorded := by
  sorry

theorem marked_generator {n m p k : ℕ} (r : Rates m p k)
    {L : ℝ} {last : Bool} {c : Chain (World n m p) n k}
    (hc : r.matches L last c) (a : Mask n k) (ha : evenMask a)
    (u v : World n m p) :
    c.spectral a u v =
      if terminal u && last then 0 else
        (1 + L⁻¹ • (r.generator - Matrix.diagonal
          (fun z : World n m p => killRate r.locus r.mutation a z.val)) :
            Matrix (World n m p) (World n m p) ℝ) u v := by
  sorry

theorem root_exit {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (r : Root V H n k) :
    Transient r.chain.full ∧ ∀ a, Transient (r.chain.spectral a) := by
  sorry

theorem root_nonneg {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]
    (r : Root V H n k) (h : H) (z : V × Pattern n k) :
    0 ≤ r.law h z := by
  sorry

theorem root_transform {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]
    (r : Root V H n k) (h : H) (a : Mask n k) :
    transform (r.law h) a = if evenMask a then r.score a h else 0 := by
  sorry

theorem root_mass {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} [DecidableEq H]
    [Fintype H] (r : Root V H n k) (u : V) :
    ∑ h, ∑ y, r.law h (u, y) = 1 := by
  sorry

theorem uniformization {V : Type*} [Fintype V] [DecidableEq V]
    (b : Matrix V V ℝ) (t L : ℝ) (hL : 0 < L) (i j : V) :
    HasSum (fun a : ℕ => poissonTerm (L * t) a * ((1 + L⁻¹ • b) ^ a) i j)
      (epochEntry b t i j) := by
  sorry

theorem poisson_factor (x y : ℝ) :
    HasSum (fun j => poissonTerm x j * y ^ j) (Real.exp (x * (y - 1))) := by
  sorry

theorem duration_action {V : Type*} [Fintype V] [DecidableEq V] {p : Matrix V V ℝ}
    (d : Duration) (hp : substochastic p) (g : V → ℝ) (i : V) :
    HasSum (fun a : ℕ => d.weight a * (p ^ a).mulVec g i) (d.action p g i) := by
  sorry

theorem epoch_integral (L rate r : ℝ) (hL : 0 < L) (hrate : 0 < rate)
    (hr : 0 ≤ r) (j : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), rate * Real.exp (-rate * t) *
      Real.exp (-r * t) * poissonTerm (L * t) j) =
        rate / (L + rate + r) * (L / (L + rate + r)) ^ j := by
  sorry

theorem integrated_action {V : Type*} [Fintype V] [DecidableEq V] (p : Matrix V V ℝ)
    (hp : substochastic p) (v : V → ℝ) (i : V)
    (L rate r : ℝ) (hL : 0 < L) (hrate : 0 < rate) (hr : 0 ≤ r) :
    (∫ t in Set.Ioi (0 : ℝ), rate * Real.exp (-rate * t) * Real.exp (-r * t) *
      (Matrix.of (epochEntry (p - 1) (L * t))).mulVec v i) =
      rate / (rate + r) * solve ((L / (L + rate + r)) • p)
        (fun u => (1 - L / (L + rate + r)) * v u) i := by
  sorry

theorem epoch_transform {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (e : Epoch V n k) (f : Distribution V n k) (a : Mask n k) :
    transform (e.run f) a = e.runMask a (transform f a) := by
  sorry

theorem epoch_mass {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {H : Type*} [Fintype H] (e : Epoch V n k)
    (f : H → Distribution V n k) (h : ∀ u, ∑ l, ∑ y, f l (u, y) = 1) (i : V) :
    ∑ l, ∑ y, e.run (f l) (i, y) = 1 := by
  sorry

theorem joint_nonneg {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}
    (r : Root V H n k) (es : List (Epoch V n k)) (h : H)
    (u : V) (y : Pattern n k) : 0 ≤ jointLaw r es u y h := by
  sorry

theorem joint_mass {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}
    [Fintype H] (r : Root V H n k) (es : List (Epoch V n k)) (u : V) :
    ∑ h, ∑ y, jointLaw r es u y h = 1 := by
  sorry

theorem topology_support {n m p k : ℕ}
    (z : Root (World n m p) (Clades n m) n k)
    (root : ∃ r : Rates m p k, ∃ L : ℝ, r.matches L true z.chain)
    (he : z.terminal = terminal) (hm : ∀ u, z.mark u = u.val.recorded)
    (es : List (Epoch (World n m p) n k))
    (valid : ∀ e ∈ es, (∃ r : Rates m p k, ∃ L : ℝ, r.matches L false e.chain) ∧
      (∃ φ, ∀ u, (e.relabel u).val = u.val.relabel φ))
    (u : World n m p) (hu : u.val.traces) (y : Pattern n k) (h : Clades n m)
    (l : Loci m) (ht : ¬LocalTree (h l)) :
    jointLaw z es u y h = 0 := by
  sorry

theorem joint_coefficients {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}
    (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (a : Mask n k) (h : H) :
    coefficient (jointLaw r es u) a h = if evenMask a then score r es u a h else 0 := by
  sorry

theorem walsh_orthogonal {n k : ℕ} (y z : Pattern n k) :
    ∑ a : Mask n k, character a y * character a z =
      if y = z then (2 : ℝ) ^ (n * k) else 0 := by
  sorry

theorem marked_fourier_inversion {n k : ℕ} {H : Type*}
    (joint : Pattern n k → H → ℝ)
    (odd_vanishes : ∀ a h, ¬ evenMask a → coefficient joint a h = 0)
    (y : Pattern n k) (h : H) :
    inversion (coefficient joint) y h = joint y h := by
  sorry

theorem posterior_inversion {n k : ℕ} {S H : Type*} [Fintype S] [Fintype H]
    (joint : S → Pattern n k → H → ℝ) (prior : S → ℝ)
    (odd_vanishes : ∀ s a h, ¬ evenMask a → coefficient (joint s) a h = 0)
    (y : Pattern n k) (s : S) (h : H)
    (positiveEvidence : 0 < ∑ s', ∑ h', prior s' * joint s' y h') :
    posteriorWeight prior (fun s' => inversion (coefficient (joint s')) y) s h =
      posteriorWeight prior (fun s' => joint s' y) s h := by
  sorry

theorem posterior_mass {S H : Type*} [Fintype S] [Fintype H]
    (joint : S → H → ℝ) (prior : S → ℝ)
    (positiveEvidence : 0 < ∑ s, ∑ h, prior s * joint s h) :
    ∑ s, ∑ h, posteriorWeight prior joint s h = 1 := by
  sorry

theorem joint_likelihood {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}
    (r : Root V H n k) (es : List (Epoch V n k)) (u : V)
    (y : Pattern n k) (h : H) :
    inversion (score r es u) y h = jointLaw r es u y h := by
  sorry

theorem joint_posterior {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H] {n k : ℕ}
    {S : Type*} [Fintype S] [Fintype H]
    (r : S → Root V H n k) (es : S → List (Epoch V n k)) (u : S → V)
    (π : S → ℝ) (y : Pattern n k)
    (positiveEvidence : 0 < ∑ s, ∑ h, π s * jointLaw (r s) (es s) (u s) y h) :
    (posteriorWeight π (fun s => inversion (score (r s) (es s) (u s)) y) =
      posteriorWeight π (fun s => jointLaw (r s) (es s) (u s) y)) ∧
      ∑ s, ∑ h, posteriorWeight π
        (fun t => inversion (score (r t) (es t) (u t)) y) s h = 1 := by
  sorry

theorem canonical_split {n : ℕ}
    (i : Fin n) (A B : Finset (Fin n)) :
    splitSide i A = splitSide i B ↔ A = B ∨ A = Bᶜ := by
  sorry

theorem concordance_mean {S : Type*} [Fintype S] {n m : ℕ}
    (w : S → Clades n m → ℝ) (i : Fin n) (A : Finset (Fin n)) :
    ∑ s, ∑ h, w s h *
      ((∑ l, if A ∈ unrooted i h l then (1 : ℝ) else 0) / m) =
    (∑ l, ∑ s, ∑ h, if A ∈ unrooted i h l then w s h else 0) / m := by
  sorry

theorem bayes_mean {A : Type*} [Fintype A] (w f : A → ℝ)
    (mass : ∑ i, w i = 1) (z : ℝ) :
    ∑ i, w i * (f i - z) ^ 2 =
      (∑ i, w i * (f i - ∑ j, w j * f j) ^ 2) + (z - ∑ j, w j * f j) ^ 2 := by
  sorry

theorem bayes_mode {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (w : A → ℝ) :
    ∃ x, (∀ y, w y ≤ w x) ∧
      ∀ y, ∑ i, (if i = x then 0 else w i) ≤ ∑ i, (if i = y then 0 else w i) := by
  sorry

theorem epoch_truncation {U : Type*} [Fintype U] [DecidableEq U]
    (b : Matrix U U ℝ) (t L : ℝ) (ht : 0 ≤ t) (hL : 0 < L)
    (hp : substochastic (1 + L⁻¹ • b))
    (v : U → ℝ) (hv : ∀ j, |v j| ≤ 1) (bound : ℕ) (i : U) :
    |∑ j, (epochEntry b t i j -
        truncatedEntry (1 + L⁻¹ • b) (L * t) bound i j) * v j| ≤
      1 - ∑ a ∈ Finset.range (bound + 1), poissonTerm (L * t) a := by
  sorry

theorem root_range {V H : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    [Fintype H] [DecidableEq H] (r : Root V H n k) (a : Mask n k)
    (ha : evenMask a) (h : H) (i : V) : |r.score a h i| ≤ 1 := by
  sorry

theorem score_error {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (es : List (Epoch V n k)) (a : Mask n k)
    (b : Epoch V n k → ℕ) (v w : V → ℝ) (δ : ℝ)
    (hv : ∀ i, |v i| ≤ 1) (hw : ∀ i, |v i - w i| ≤ δ) (i : V) :
    |(es.foldr (fun e => e.runMask a) v) i - approximant es a b w i| ≤
      (es.map fun e => e.duration.tail (b e)).sum + δ := by
  sorry

theorem mask_count (n k : ℕ) (hn : 0 < n) :
    ∑ a : Mask n k, (if evenMask a then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ n / 2) ^ k := by
  sorry

theorem inversion_error {H : Type*} {n k : ℕ}
    (hn : 0 < n) (f g : Mask n k → H → ℝ) (ε : ℝ)
    (y : Pattern n k) (h : H)
    (hfg : ∀ a, evenMask a → |f a h - g a h| ≤ ε) :
    |inversion f y h - inversion g y h| ≤ ε / 2 ^ k := by
  sorry

theorem posterior_interval {A : Type*} [Fintype A]
    (low w high : A → ℝ) (h₀ : ∀ i, 0 ≤ low i)
    (hl : ∀ i, low i ≤ w i) (hh : ∀ i, w i ≤ high i)
    (h : 0 < ∑ i, low i) (i : A) :
    low i / (∑ j, high j) ≤ w i / (∑ j, w j) ∧
      w i / (∑ j, w j) ≤ high i / (∑ j, low j) := by
  sorry

theorem initial_labels {n p : ℕ}
    (label : Samples n → Fin p) (m : ℕ) :
    stationed (start label m) label := by
  sorry

theorem boundary_labels {n m p : ℕ}
    (s : State n m p) (label : Samples n → Fin p)
    (h : stationed s label) (φ : Fin p → Fin p) :
    stationed (s.relabel φ) (φ ∘ label) := by
  sorry

theorem event_labels {n m p k : ℕ}
    (r : Rates m p k) (same : ∀ x y, 0 < r.coal x y → x = y)
    (u : World n m p) (label : Samples n → Fin p) (h : stationed u.val label)
    (e : Event n m p) (he : allowed u e) (hr : 0 < r.intensity e) :
    stationed (nextState u.val e) label := by
  sorry

theorem joined_persists {n m p : ℕ}
    (s : State n m p) (l : Loci m) (i j : Samples n)
    (h : joined s l i j) (e : Event n m p) : joined (nextState s e) l i j := by
  sorry

theorem pair_rate {n m p k : ℕ}
    (r : Rates m p k) (u : World n m p) (labels : Samples n → Fin p)
    (hp : stationed u.val labels) (l : Loci m) (i j : Samples n) (h : ¬joined u.val l i j) :
    ∑ e, (if allowed u e ∧ joined (nextState u.val e) l i j then r.intensity e else 0) =
      (r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2 := by
  sorry

theorem constant_hazard {V : Type*} [Fintype V] [DecidableEq V] (p : Matrix V V ℝ)
    (D : Set V) (closed : ∀ u ∈ D, ∀ v, p u v ≠ 0 → v ∈ D)
    (v : V → ℝ) (L t c : ℝ) (hL : 0 < L)
    (h : ∀ u ∈ D, p.mulVec v u = (1 - c / L) * v u) (i : V) (hi : i ∈ D) :
    HasSum (fun j => poissonTerm (L * t) j * (p ^ j).mulVec v i)
      (Real.exp (-c * t) * v i) := by
  sorry

theorem pair_survival {n m p k : ℕ}
    (r : Rates m p k) (same : ∀ x y, 0 < r.coal x y → x = y)
    (L t : ℝ) (hL : 0 < L) (labels : Samples n → Fin p) (l : Loci m)
    (i j : Samples n) (u : World n m p) (hu : stationed u.val labels) :
    HasSum (fun b : ℕ => poissonTerm (L * t) b * (r.graph L false ^ b).mulVec
        (fun v : World n m p => if joined v.val l i j then 0 else 1) u)
      (Real.exp (-((r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2) * t) *
        (if joined u.val l i j then 0 else 1)) := by
  sorry

theorem clock_law (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu) (hd : 0 ≤ d) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d ∧
      0 < clockMoment c nu d ∧ clockMoment c nu d ≤ 1 := by
  sorry

theorem clock_moment_integral (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu)
    (hd : 0 ≤ d) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * nu * (d + t)) *
        (c * Real.exp (-c * t))) = clockMoment c nu d := by
  sorry

theorem clock_moment_order (c nu d₁ d₂ : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    clockMoment c nu d₁ > clockMoment c nu d₂ ↔ d₁ < d₂ := by
  sorry

theorem recover_date (c nu d : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    Real.log (clockMoment c nu d * (c + 4 * nu) / c) / (-4 * nu) = d := by
  sorry

theorem threshold_clade {A : Type*} (d : A → A → ℝ) (a b : A)
    (c nu : ℝ) (hc : 0 < c) (hnu : 0 < nu) :
    {i | i = a ∨ clockMoment c nu (d a b) ≤ clockMoment c nu (d a i)} =
      {i | i = a ∨ d a i ≤ d a b} := by
  sorry

end LinkedConcordanceChallenge
