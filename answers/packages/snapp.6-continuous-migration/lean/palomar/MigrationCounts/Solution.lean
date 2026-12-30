module

public import MigrationCounts

@[expose] public section
namespace MigrationCountsChallenge

open MigrationCounts Finset

open Filter Topology

theorem size_lose {D : Type*} [Fintype D] [DecidableEq D]
    (x : Counts D) (i : Tag D) (hi : 0 < x i) :
    size (lose x i) + 1 = size x := by
  exact MigrationCounts.size_lose x i hi

theorem size_move {D : Type*} [Fintype D] [DecidableEq D]
    (x : Counts D) (i : Tag D) (d : D) (hi : 0 < x i) :
    size (move x i d) = size x := by
  exact MigrationCounts.size_move x i d hi

theorem intensity_bound {D : Type*} [Fintype D] [DecidableEq D]
    (R : Rates D) (n : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : ∀ i, R.reset i + R.reset (other i) + ∑ d, R.jump i.1 d ≤ a)
    (hc : ∀ d, R.coal d ≤ b) (x : Counts D) (h : size x ≤ n) :
    intensity R x ≤ n * (a + b / 2 * ((n - 1 : ℕ) : ℝ)) := by
  exact MigrationCounts.intensity_bound R n a b ha hb hr hc x h

theorem step_mass {D : Type*} [Fintype D] [DecidableEq D]
    (R : Rates D) (c : ℝ) (x : Counts D) :
    step R c (fun _ => 1) x = (c - ∑ i, (x i : ℝ) * killed R x i) / c := by
  exact MigrationCounts.step_mass R c x

theorem step_mono {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f g : Payoff D) (h : ∀ x, size x ≤ n → f x ≤ g x)
    (x : Counts D) (hx : size x ≤ n) :
    step R C.rate f x ≤ step R C.rate g x := by
  exact MigrationCounts.step_mono C f g h x hx

theorem step_range {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f : Payoff D) (hf : RangeAt n f) :
    RangeAt n (step R C.rate f) := by
  exact MigrationCounts.step_range C f hf

theorem chain_close {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f g : Payoff D) (ε : ℝ) (he : 0 ≤ ε) (h : CloseAt n f g ε) (k : ℕ) :
    CloseAt n (chain R C.rate k f) (chain R C.rate k g) ε := by
  exact MigrationCounts.chain_close C f g ε he h k

theorem lump_rate {D L : Type*} [DecidableEq D] [Fintype L] [DecidableEq L] [Fintype D]
    (R : Rates D) (z : Labels D L) :
    labelRate R z = intensity R (compress z) := by
  exact MigrationCounts.lump_rate R z

theorem lump_step {D L : Type*} [DecidableEq D] [Fintype L] [DecidableEq L] [Fintype D]
    (R : Rates D) (c : ℝ) (f : Payoff D) (z : Labels D L) :
    labelStep R c (f ∘ compress) z = step R c f (compress z) := by
  exact MigrationCounts.lump_step R c f z

theorem lump_chain {D L : Type*} [DecidableEq D] [Fintype L] [DecidableEq L] [Fintype D]
    (R : Rates D) (c : ℝ) (f : Payoff D) (k : ℕ) :
    (labelStep R c)^[k] (f ∘ compress (L := L)) = chain R c k f ∘ compress := by
  exact MigrationCounts.lump_chain (L := L) R c f k

theorem lump_epoch {D L : Type*} [DecidableEq D] [Fintype L] [DecidableEq L] [Fintype D]
    (R : Rates D) (c t : ℝ) (f : Payoff D) (z : Labels D L) :
    labelEpoch R c t (f ∘ compress) z = epoch R c t f (compress z) := by
  exact MigrationCounts.lump_epoch R c t f z

theorem tick_convolution {D : Type*} [Fintype D] [DecidableEq D]
    (R : Rates D) (c d : ℝ) (hc : 0 < c) (hd : 0 < c + d)
    (t : ℝ) (f : Payoff D) (x : Counts D) (k : ℕ) :
    wt ((c+d)*t) k * chain R (c+d) k f x =
    ∑ j ∈ range (k+1), wt (c*t) j * chain R c j f x * wt (d*t) (k-j) := by
  exact MigrationCounts.tick_convolution R c d hc hd t f x k

theorem change_clock {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (C' : Clock R n) (t : ℝ) (ht : 0 ≤ t) (f : Payoff D)
    (hf : RangeAt n f) (x : Counts D) (hx : size x ≤ n) :
    epoch R C.rate t f x = epoch R C'.rate t f x := by
  exact MigrationCounts.change_clock C C' t ht f hf x hx

theorem first_event {D : Type*} [Fintype D] [DecidableEq D]
    (R : Rates D) (c : ℝ) (f : Payoff D) (x : Counts D) :
    step R c f x = (c * f x + generator R f x) / c := by
  exact MigrationCounts.first_event R c f x

theorem unit_weights {D : Type*} [Fintype D]
    (R : Rates D) (ρ : ℝ) (hr : FloorRate R ρ) :
    Dissipates R (fun _ => 1) ρ := by
  exact MigrationCounts.unit_weights R ρ hr

theorem unit_potential {D : Type*} [Fintype D]
    (x : Counts D) : potential (fun _ => 1) x = active x := by
  exact MigrationCounts.unit_potential x

theorem drift {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (v : D → ℝ) (ρ : ℝ) (h : Dissipates R v ρ) (x : Counts D) :
    step R C.rate (potential v) x ≤ (1 - ρ / C.rate) * potential v x := by
  exact MigrationCounts.drift C v ρ h x

theorem root_limit {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (x : Counts D) (hx : size x ≤ n) :
    Tendsto (fun k => chain R C.rate k terminal x) atTop (𝓝 (stationary R C.rate x)) := by
  exact MigrationCounts.root_limit C x hx

theorem root_boundary {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    : Boundary n (stationary R C.rate) := by
  exact MigrationCounts.root_boundary C

theorem root_bracket {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    chain R C.rate k terminal x ≤ stationary R C.rate x ∧
    stationary R C.rate x ≤ chain R C.rate k (fun _ => 1) x := by
  exact MigrationCounts.root_bracket C k x hx

theorem root_equation {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (x : Counts D) (hx : size x ≤ n) :
    step R C.rate (stationary R C.rate) x = stationary R C.rate x := by
  exact MigrationCounts.root_equation C x hx

theorem root_generator {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (x : Counts D) (hx : size x ≤ n) :
    generator R (stationary R C.rate) x = 0 := by
  exact MigrationCounts.root_generator C x hx

theorem forget {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n) {v : D → ℝ} {ρ : ℝ}
    (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f g : Payoff D) (hf : Boundary n f) (hg : Boundary n g)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    |chain R C.rate k f x - chain R C.rate k g x| ≤
      (1 - ρ / C.rate) ^ k * potential v x := by
  exact MigrationCounts.forget C h hc f g hf hg k x hx

theorem root_width {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n) {v : D → ℝ} {ρ : ℝ}
    (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    chain R C.rate k (fun _ => 1) x - chain R C.rate k terminal x ≤
      (1 - ρ / C.rate) ^ k * potential v x := by
  exact MigrationCounts.root_width C h hc k x hx

theorem root_convergence {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n) {v : D → ℝ} {ρ : ℝ}
    (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f : Payoff D) (hf : Boundary n f) (x : Counts D) (hx : size x ≤ n) :
    Tendsto (fun k => chain R C.rate k f x) atTop (𝓝 (stationary R C.rate x)) := by
  exact MigrationCounts.root_convergence C h hc f hf x hx

theorem root_unique {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n) {v : D → ℝ} {ρ : ℝ}
    (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (f : Payoff D) (hf : Boundary n f) (hg : ∀ x, size x ≤ n → generator R f x = 0)
    (x : Counts D) (hx : size x ≤ n) : f x = stationary R C.rate x := by
  exact MigrationCounts.root_unique C h hc f hf hg x hx

theorem isolated_root {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    {ρ : ℝ} (hr : FloorRate R ρ) (hc : ρ ≤ C.rate)
    (hj : ∀ d j, R.jump d j = 0) (x : Counts D) (hx : size x ≤ n) :
    stationary R C.rate x = isolated R x := by
  exact MigrationCounts.isolated_root C hr hc hj x hx

theorem generator_consistency {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Rates D) (f : Payoff D) (hf : Consistent n f) :
    Consistent n (generator R f) := by
  exact MigrationCounts.generator_consistency R f hf

theorem chain_consistency {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Rates D) (c : ℝ) (f : Payoff D) (hf : Consistent n f) (k : ℕ) :
    Consistent n (chain R c k f) := by
  exact MigrationCounts.chain_consistency R c f hf k

theorem root_consistency {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate) :
    Consistent n (stationary R C.rate) := by
  exact MigrationCounts.root_consistency C h hc

theorem weights (q : ℝ) : HasSum (wt q) (Real.exp q) := by
  exact MigrationCounts.weights q

theorem weighted {q : ℝ} (hq : 0 ≤ q) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun k => wt q k * a k) := by
  exact MigrationCounts.weighted hq a ha

theorem epoch_boundary {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f : Payoff D) (hf : Boundary n f) (t : ℝ) (ht : 0 ≤ t) :
    Boundary n (epoch R C.rate t f) := by
  exact MigrationCounts.epoch_boundary C f hf t ht

theorem epoch_close {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f g : Payoff D) (hf : RangeAt n f) (hg : RangeAt n g)
    (ε : ℝ) (he : 0 ≤ ε) (h : CloseAt n f g ε) (t : ℝ) (ht : 0 ≤ t) :
    CloseAt n (epoch R C.rate t f) (epoch R C.rate t g) ε := by
  exact MigrationCounts.epoch_close C f g hf hg ε he h t ht

theorem epoch_consistency {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    (f : Payoff D) (hf : RangeAt n f) (hs : Consistent n f)
    (t : ℝ) (ht : 0 ≤ t) : Consistent n (epoch R C.rate t f) := by
  exact MigrationCounts.epoch_consistency C f hf hs t ht

theorem route_exact {D : Type*} [Fintype D] [DecidableEq D]
    (P : Parents D) (f : Payoff D) (xs : List (Tag D)) :
    route P f (tally xs) = assign P f xs 0 := by
  exact MigrationCounts.route_exact P f xs

theorem join_exact {D : Type*} [Fintype D] [DecidableEq D]
    (p : D → D) (f : Payoff D) (x : Counts D) :
    route (joinParents p) f x = f (send p x) := by
  exact MigrationCounts.join_exact p f x

theorem size_send {D : Type*} [Fintype D] [DecidableEq D]
    (p : D → D) (x : Counts D) : size (send p x) = size x := by
  exact MigrationCounts.size_send p x

theorem route_boundary {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (P : Parents D) (f : Payoff D) (hf : Boundary n f) :
    Boundary n (route P f) := by
  exact MigrationCounts.route_boundary P f hf

theorem route_consistency {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (P : Parents D) (f : Payoff D) (hf : Consistent n f) :
    Consistent n (route P f) := by
  exact MigrationCounts.route_consistency P f hf

theorem route_tube {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (P : Parents D) (l f u : Payoff D) (ε : ℝ) (h : Tube n l f u ε) :
    Tube n (route P l) (route P f) (route P u) ε := by
  exact MigrationCounts.route_tube P l f u ε h

theorem schedule_law {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (ss : List (Period D n)) (f : Payoff D)
    (hf : Boundary n f) (hs : Consistent n f) :
    Boundary n (schedule ss f) ∧ Consistent n (schedule ss f) := by
  exact MigrationCounts.schedule_law ss f hf hs

theorem likelihood_law {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (ss : List (Period D n)) :
    Boundary n (likelihood C ss) ∧ Consistent n (likelihood C ss) := by
  exact MigrationCounts.likelihood_law C h hc ss

theorem duality {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Rates D) (f : Payoff D) (h : Consistent n f)
    (x : Counts D) (hx : size x ≤ n) : siteGenerator R f x = generator R f x := by
  exact MigrationCounts.duality R f h x hx

theorem site_chain {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Rates D) (c : ℝ) (f : Payoff D) (h : Consistent n f)
    (k : ℕ) (x : Counts D) (hx : size x ≤ n) :
    (siteStep R c)^[k] f x = chain R c k f x := by
  exact MigrationCounts.site_chain R c f h k x hx

theorem site_epoch {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Rates D) (c t : ℝ) (f : Payoff D) (h : Consistent n f)
    (x : Counts D) (hx : size x ≤ n) :
    siteEpoch R c t f x = epoch R c t f x := by
  exact MigrationCounts.site_epoch R c t f h x hx

theorem site_schedule {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (ss : List (Period D n)) (f : Payoff D)
    (hf : Boundary n f) (h : Consistent n f) (x : Counts D) (hx : size x ≤ n) :
    siteSchedule ss f x = schedule ss f x := by
  exact MigrationCounts.site_schedule ss f hf h x hx

theorem site_likelihood {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (ss : List (Period D n)) (x : Counts D) (hx : size x ≤ n) :
    siteGenerator R (stationary R C.rate) x = 0 ∧
    siteSchedule ss (stationary R C.rate) x = likelihood C ss x := by
  exact MigrationCounts.site_likelihood C h hc ss x hx

theorem pairs_multiplicity (g r : ℕ) (f : Payoff Unit) :
    readout f (pairs g r) = alleleCounts f g r := by
  exact MigrationCounts.pairs_multiplicity g r f

theorem snapp_branch (R : Rates Unit) (f : Payoff Unit) (g r : ℕ) :
    alleleCounts (siteGenerator R f) g r =
    branch (R.reset ((),false)) (R.reset ((),true)) (R.coal ()) (alleleCounts f) g r := by
  exact MigrationCounts.snapp_branch R f g r

theorem count_branch (R : Rates Unit) (f : Payoff Unit) (g r n : ℕ) (hf : Consistent n f)
    (h : g+r ≤ n) :
    readout (generator R f) (pairs g r) =
    branch (R.reset ((),false)) (R.reset ((),true)) (R.coal ()) (alleleCounts f) g r := by
  exact MigrationCounts.count_branch R f g r n hf h

theorem daughters_send (a b g r : ℕ) :
    send (fun _ => false) (daughters a b g r) = daughters 0 0 (a+g) (b+r) := by
  exact MigrationCounts.daughters_send a b g r

theorem snapp_join (f : Payoff Bool) (a b g r : ℕ) :
    readout (route (joinParents fun _ => false) f) (daughters a b g r) =
    ways a b * ways g r / ways (a+g) (b+r) * readout f (daughters 0 0 (a+g) (b+r)) := by
  exact MigrationCounts.snapp_join f a b g r

theorem omitted_mass {q : ℝ} {K : ℕ}
    (hq : 0 ≤ q) (hK : ratio q K < 1) :
    Real.exp q - prefixMass q K ∈ Set.Icc (0:ℝ) (tailCap q K) := by
  exact MigrationCounts.omitted_mass hq hK

theorem ratio_limit (q : ℝ) : Tendsto (ratio q) atTop (𝓝 0) := by
  exact MigrationCounts.ratio_limit q

theorem allowance_limit {q : ℝ}
    (hq : 0 ≤ q) : Tendsto (allowance q) atTop (𝓝 0) := by
  exact MigrationCounts.allowance_limit hq

theorem enclosure {q : ℝ} {K : ℕ}
    (hq : 0 ≤ q) (hK : ratio q K < 1) (l a u : ℕ → ℝ)
    (h : ∀ k, Encloses (l k) (a k) (u k)) :
    Encloses (lower q K l) (blend q a) (upper q K u) := by
  exact MigrationCounts.enclosure hq hK l a u h

theorem enclosure_width {q : ℝ} {K : ℕ}
    (hq : 0 ≤ q) (hK : ratio q K < 1) (l u : ℕ → ℝ)
    (ε : ℝ) (he : 0 ≤ ε) (h : ∀ k, u k - l k ≤ ε) :
    upper q K u - lower q K l ≤ ε + allowance q K := by
  exact MigrationCounts.enclosure_width hq hK l u ε he h

theorem enclosure_exact_width (q : ℝ) (K : ℕ) (a : ℕ → ℝ) :
    upper q K a - lower q K a = allowance q K := by
  exact MigrationCounts.enclosure_exact_width q K a

theorem epoch_tube {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (s : Period D n) (l f u : Payoff D) (ε : ℝ) (he : 0 ≤ ε)
    (h : Tube n l f u ε) :
    Tube n (loEpoch s l) (epoch s.R s.C.rate s.t f) (hiEpoch s u)
      (ε + allowance (s.C.rate * s.t) s.K) := by
  exact MigrationCounts.epoch_tube s l f u ε he h

theorem schedule_tube {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (ss : List (Period D n)) (l f u : Payoff D) (ε : ℝ) (he : 0 ≤ ε)
    (h : Tube n l f u ε) :
    Tube n (loSchedule ss l) (schedule ss f) (hiSchedule ss u) (ε + budget ss) := by
  exact MigrationCounts.schedule_tube ss l f u ε he h

theorem certified {D : Type*} [Fintype D] [DecidableEq D] {R : Rates D} {n : ℕ} (C : Clock R n)
    {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate)
    (m : ℝ) (hm : 0 ≤ m) (hv : ∀ d, v d ≤ m) (ss : List (Period D n)) (k : ℕ) :
    Tube n (lowerLikelihood C ss k) (likelihood C ss) (upperLikelihood C ss k)
      ((1 - ρ / C.rate) ^ k * (n * m) + budget ss) := by
  exact MigrationCounts.certified C h hc m hm hv ss k

theorem normalized {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hc : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) :
    ∑ t ∈ s.powerset, f (profile c s t) = 1 := by
  exact MigrationCounts.normalized f hf hc c s hs

theorem event_card {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x) :
    (event c s x).card = MigrationCounts.multiplicity x := by
  exact MigrationCounts.event_card c s x hc

theorem readout_exact {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    (c : L → D) (s : Finset L) (x : Counts D) (hc : Compatible c s x)
    (f : Payoff D) :
    ∑ t ∈ event c s x, f (profile c s t) = readout f x := by
  exact MigrationCounts.readout_exact c s x hc f

theorem count_total {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hg : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) :
    ∑ x ∈ s.powerset.image (profile c s), readout f x = 1 := by
  exact MigrationCounts.count_total f hf hg c s hs

theorem readout_interval {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    {n : ℕ} (c : L → D) (s : Finset L) (hs : s.card ≤ n)
    (x : Counts D) (hc : Compatible c s x) (l f u : Payoff D) (ε : ℝ) (h : Tube n l f u ε)
    (hf : Boundary n f) (hg : Consistent n f) :
    Encloses (readout l x) (readout f x) (clipped u x) ∧
    clipped u x - readout l x ≤ MigrationCounts.multiplicity x * ε := by
  exact MigrationCounts.readout_interval c s hs x hc l f u ε h hf hg

theorem ascertainable {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]
    {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hg : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) (t : Finset L) (ht : t ⊆ s)
    (hx₀ : profile c s t ≠ profile c s ∅) (hx₁ : profile c s t ≠ profile c s s)
    (h₀₁ : profile c s ∅ ≠ profile c s s) :
    readout f (profile c s t) + readout f (profile c s ∅) + readout f (profile c s s) ≤ 1 := by
  exact MigrationCounts.ascertainable f hf hg c s hs t ht hx₀ hx₁ h₀₁

theorem ascertainment (l a u l₀ a₀ u₀ l₁ a₁ u₁ : ℝ) (h : Encloses l a u)
    (h₀ : Encloses l₀ a₀ u₀) (h₁ : Encloses l₁ a₁ u₁)
    (hd : u₀ + u₁ < 1) (ht : a + a₀ + a₁ ≤ 1) :
    Encloses (l / (1-l₀-l₁)) (a / (1-a₀-a₁)) (min 1 (u / (1-u₀-u₁))) := by
  exact MigrationCounts.ascertainment l a u l₀ a₀ u₀ l₁ a₁ u₁ h h₀ h₁ hd ht

theorem panel {I : Type*} (s : Finset I) (l a u : I → ℝ)
    (h : ∀ i ∈ s, Encloses (l i) (a i) (u i)) :
    Encloses (∏ i ∈ s, l i) (∏ i ∈ s, a i) (∏ i ∈ s, u i) := by
  exact MigrationCounts.panel s l a u h

theorem posterior {I : Type*} [Fintype I] (prior l a u : I → ℝ)
    (hp : ∀ i, 0 ≤ prior i) (h : ∀ i, Encloses (l i) (a i) (u i))
    (hd : 0 < ∑ i, prior i * l i) (i : I) :
    Encloses (prior i * l i / ∑ j, prior j * u j) (prior i * a i / ∑ j, prior j * a j)
      (min 1 (prior i * u i / ∑ j, prior j * l j)) := by
  exact MigrationCounts.posterior prior l a u hp h hd i

end MigrationCountsChallenge
