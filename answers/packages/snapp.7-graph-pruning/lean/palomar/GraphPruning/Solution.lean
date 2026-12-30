module

public import GraphPruning

@[expose] public section

namespace GraphPruning
open Finset Filter Topology Set

theorem coalescence_generator (x : ℝ) (f : Bool → Bool → ℝ) :
    meanBit x (fun b => f b b) - meanPair x f =
      x * (1 - x) * (f false false + f true true - f false true - f true false) := by
  exact GraphPruning.Proof.coalescence_generator x f

theorem one_carrier_generator (x fromZero fromOne selection : ℝ) (f : Bool → ℝ)
    (hu : 0 ≤ fromZero) (hv : 0 ≤ fromOne) :
    (if fromZero + fromOne = 0 then 0 else
       (fromZero + fromOne) * (meanBit (fromZero / (fromZero + fromOne)) f - meanBit x f)) +
    |selection| * (meanPair x (fun a b => f (selectType (decide (0 < selection)) a b)) - meanBit x f) =
      oneCarrierDrift x fromZero fromOne selection * (f true - f false) := by
  exact GraphPruning.Proof.one_carrier_generator x fromZero fromOne selection f hu hv

theorem migration_generator (x y rate : ℝ) (f : Bool → ℝ) :
    rate * (meanBit y f - meanBit x f) =
      rate * (y - x) * (f true - f false) := by
  exact GraphPruning.Proof.migration_generator x y rate f

theorem pulse_generator {m : ℕ} (w x : Fin m → ℝ) (f : Bool → ℝ)
    (hw : ∑ i : Fin m, w i = 1) :
    (∑ i : Fin m, w i * meanBit (x i) f) = meanBit (∑ i : Fin m, w i * x i) f := by
  exact GraphPruning.Proof.pulse_generator w x f hw

theorem rises {n : ℕ} (g : Graph n) (z : ↥(detached g) → Bool) (v p : Fin n) (f : Bool → Bool)
    (h : parentRule g z v = some (p,f)) : v < p := by
  exact GraphPruning.Proof.rises g z v p f h

theorem settled {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) (z : ↥(detached g) → Bool) (k : ℕ)
    (v : Fin n) (b : Bool) (hv : v.val ≤ k) :
    message g obs z (k+1) v b = message g obs z k v b := by
  exact GraphPruning.Proof.settled g obs z k v b hv

theorem forest_pruning {n : ℕ} (g : Graph n) (obs : Fin n → Option Bool) :
    (∑ fixed : ↥(detached g) → Bool, forestMass g obs fixed) = mass g obs := by
  exact GraphPruning.Proof.forest_pruning g obs

theorem family_product (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (s : ℝ)
    (hs : HasSum w s) (n : ℕ) :
    HasSum (fun b : Fin n → ℕ => ∏ i, w (b i)) (s ^ n) := by
  exact GraphPruning.Proof.family_product w hw s hs n

theorem yule_moment (n : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hmax : q ≤ 1)
    (hz : 0 ≤ z) (hr : (1-q)*z < 1) :
    HasSum (fun b : Fin n → ℕ => ∏ i, yuleBirthMass q (b i) * z ^ b i)
      ((q / (1 - (1-q)*z))^n) := by
  exact GraphPruning.Proof.yule_moment n q z hq hmax hz hr

theorem yule_pruning_bound (n : ℕ) (q : ℝ) (hmin : 1 / 2 < q) (hmax : q ≤ 1) :
    (∑' births : Fin n → ℕ,
        ∏ a : Fin n, yuleBirthMass q (births a) * 2 ^ births a) =
      (q / (2 * q - 1)) ^ n := by
  exact GraphPruning.Proof.yule_pruning_bound n q hmin hmax

theorem yule_overflow (n K : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hmax : q ≤ 1)
    (hz : 1 < z) (hr : (1-q)*z < 1) :
    (∑' b : Fin n → ℕ, if K ≤ ∑ i, b i then ∏ i, yuleBirthMass q (b i) else 0)
      ≤ (q / (1-(1-q)*z))^n / z^K := by
  exact GraphPruning.Proof.yule_overflow n K q z hq hmax hz hr

theorem overflow_limit (n : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hm : q ≤ 1)
    (hz : 1 < z) (hr : (1-q)*z < 1) :
    Tendsto (fun K : ℕ => ∑' b : Fin n → ℕ,
      if K ≤ ∑ i, b i then ∏ i, yuleBirthMass q (b i) else 0) atTop (𝓝 0) := by
  exact GraphPruning.Proof.overflow_limit n q z hq hm hz hr

theorem admissible_radius (q : ℝ) (h : 0 < q) :
    1 < 1 + q/2 ∧ (1-q) * (1+q/2) < 1 := by
  exact GraphPruning.Proof.admissible_radius q h

theorem ascertainment_tilt {G : Type*} [Fintype G] (ν keep site : G → ℝ)
    (_hν : ∀ g, 0 ≤ ν g) (hsite : ∀ g, 0 ≤ site g ∧ site g ≤ keep g)
    (ha : 0 < acceptedProbability ν keep) :
    (∑ g : G, (ν g * keep g / acceptedProbability ν keep) * (site g / keep g)) =
      (∑ g : G, ν g * site g) / acceptedProbability ν keep := by
  exact GraphPruning.Proof.ascertainment_tilt ν keep site _hν hsite ha

theorem countable_tilt {G : Type*} (ν keep site : G → ℝ)
    (hsite : ∀ g, 0 ≤ site g ∧ site g ≤ keep g) (a : ℝ) :
    (∑' g : G, (ν g * keep g / a) * (site g / keep g)) = (∑' g, ν g * site g) / a := by
  exact GraphPruning.Proof.countable_tilt ν keep site hsite a

theorem waiting_time (a : ℝ) (ha : 0 < a) (hm : a ≤ 1) :
    HasSum (fun j : ℕ => (1-a)^j) (1/a) := by
  exact GraphPruning.Proof.waiting_time a ha hm

theorem count_total (m : ℕ) (x : ℝ) :
    (∑ k ∈ range (m+1), (m.choose k : ℝ) * block k (m-k) x) = 1 := by
  exact GraphPruning.Proof.count_total m x

theorem all_counts {D : Type*} [Fintype D] [DecidableEq D] (n : D → ℕ) (x : D → ℝ) :
    (∑ k : (i : D) → Fin (n i+1), ∏ i,
      ((n i).choose (k i) : ℝ) * block (k i) (n i-k i) (x i)) = 1 := by
  exact GraphPruning.Proof.all_counts n x

theorem pulse_labels {L I J : Type*} [Fintype L] [DecidableEq L] [Fintype J]
    (w : I → J → ℝ) (hw : ∀ i, ∑ j, w i j = 1)
    (pop : L → I) (b : L → Bool) (x : J → ℝ) :
    (∏ a, bern (∑ j, w (pop a) j * x j) (b a)) =
      ∑ f : L → J, (∏ a, w (pop a) (f a)) * ∏ a, bern (x (f a)) (b a) := by
  exact GraphPruning.Proof.pulse_labels w hw pop b x

theorem pulse_order {L I J : Type*} [Fintype L] [Fintype J] [DecidableEq L]
    (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j) (pop : L → I)
    (v p : (L → J) → ℝ) (hv : ∀ f, 0 ≤ v f ∧ v f ≤ p f) :
    0 ≤ (∑ f : L → J, (∏ a, w (pop a) (f a)) * v f) ∧
    (∑ f : L → J, (∏ a, w (pop a) (f a)) * v f) ≤
      ∑ f : L → J, (∏ a, w (pop a) (f a)) * p f := by
  exact GraphPruning.Proof.pulse_order w hw pop v p hv

theorem block_deriv (r w : ℕ) (x : ℝ) : HasDerivAt (block r w) (slope r w x) x := by
  exact GraphPruning.Proof.block_deriv r w x

theorem slope_deriv (r w : ℕ) (x : ℝ) : HasDerivAt (slope r w) (curvature r w x) x := by
  exact GraphPruning.Proof.slope_deriv r w x

theorem spend_red (r w : ℕ) (x : ℝ) :
    x*r*block (r-1) w x = r*block r w x := by
  exact GraphPruning.Proof.spend_red r w x

theorem spend_white (r w : ℕ) (x : ℝ) :
    (1-x)*w*block r (w-1) x = w*block r w x := by
  exact GraphPruning.Proof.spend_white r w x

theorem reset_identity (u v : ℝ) (r w : ℕ) (x : ℝ) :
    resetPart u v r w x = (u*(1-x) - v*x)*slope r w x := by
  exact GraphPruning.Proof.reset_identity u v r w x

theorem move_identity (r w : ℕ) (x y : ℝ) :
    movePart r w x y = (y-x)*slope r w x := by
  exact GraphPruning.Proof.move_identity r w x y

theorem branch_identity (s : ℝ) (r w : ℕ) (x : ℝ) :
    |s| * branchPart (decide (0 < s)) r w x = s*x*(1-x)*slope r w x := by
  exact GraphPruning.Proof.branch_identity s r w x

theorem merge_identity (r w : ℕ) (x : ℝ) :
    mergePart r w x = x*(1-x)*curvature r w x/2 := by
  exact GraphPruning.Proof.merge_identity r w x

theorem moment_generator (r w : ℕ) (x u v c s : ℝ) :
    c * mergePart r w x + resetPart u v r w x +
        |s| * branchPart (decide (0 < s)) r w x =
      c / 2 * x * (1-x) * curvature r w x + oneCarrierDrift x u v s * slope r w x := by
  exact GraphPruning.Proof.moment_generator r w x u v c s

theorem tangent_le {T : ℝ} {f g df dg : ℝ → ℝ}
    (h₀ : g 0 ≤ f 0) (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (dg t) (Icc 0 T) t)
    (hd : ∀ t ∈ Icc 0 T, dg t ≤ df t) (t : ℝ) (ht : t ∈ Icc 0 T) :
    g t ≤ f t := by
  exact GraphPruning.Proof.tangent_le h₀ hf hg hd t ht

theorem deriv_term (s : Set ℝ) (t : ℝ) (k : ℕ) :
    HasDerivWithinAt (fun y => term y (k+1)) (term t k) s t := by
  exact GraphPruning.Proof.deriv_term s t k

theorem apply_mono {X : Type*} [Fintype X] (C : ClockTable X) {v w : X → ℝ} (h : ∀ i, v i ≤ w i) (i : X) :
    applyTable C v i ≤ applyTable C w i := by
  exact GraphPruning.Proof.apply_mono C h i

theorem deriv_sum {X : Type*} [Fintype X] (C : ClockTable X) (v : X → ℝ) (k : ℕ) (i : X) (s : Set ℝ)
    (t : ℝ) :
    HasDerivWithinAt (fun u => sectionSum C v (k+1) u i)
      (applyTable C (sectionSum C v k t) i) s t := by
  exact GraphPruning.Proof.deriv_sum C v k i s t

theorem section_zero {X : Type*} [Fintype X] (C : ClockTable X) (v : X → ℝ) (i : X)
    (k : ℕ) : sectionSum C v k 0 i = v i := by
  exact GraphPruning.Proof.section_zero C v i k

theorem exp_update {X : Type*} [Fintype X] (C : ClockTable X) {p dp : ℝ → X → ℝ} {T : ℝ}
    (h : Dominates C p dp T) (i : X)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => eff C p u i)
      (Real.exp (C.rate*t) * (dp t i + C.rate * p t i)) (Icc 0 T) t := by
  exact GraphPruning.Proof.exp_update C h i t ht

theorem section_le {X : Type*} [Fintype X] (C : ClockTable X) {p dp : ℝ → X → ℝ} {T : ℝ}
    (h : Dominates C p dp T)
    (v : X → ℝ) (hv : ∀ i, v i ≤ p 0 i) (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : X) :
    sectionSum C v k t i ≤ eff C p t i := by
  exact GraphPruning.Proof.section_le C h v hv k t ht i

theorem exp_ceiling {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (h : 2*u ≤ (k:ℝ)+2) :
    Real.exp u ≤ expCeiling u k := by
  exact GraphPruning.Proof.exp_ceiling hu h

theorem table_certificate {X : Type*} [Fintype X] (C : ClockTable X) {p dp : ℝ → X → ℝ} {T : ℝ}
    (h : Dominates C p dp T)
    (v : X → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ p 0 i) (k : ℕ)
    (ht : 0 ≤ T) (hk : 2 * (C.rate*T) ≤ (k:ℝ)+2) (i : X) :
    0 ≤ certified C v k T i ∧ certified C v k T i ≤ p T i := by
  exact GraphPruning.Proof.table_certificate C h v hv k ht hk i

theorem event_mass {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (pick : I → ℝ) (maps : I → J → K) (old : J → ℝ) :
    ∑ k, childLaw pick maps old k = (∑ i, pick i) * ∑ j, old j := by
  exact GraphPruning.Proof.event_mass pick maps old

theorem commute_step {X Y : Type*} [Fintype X] [Fintype Y] (C : ClockTable X) (A : ClockTable Y)
    (w : Y → X → ℝ) (h : intertwines C A w) (v : X → ℝ) (y : Y) :
    marginal w (applyTable C v) y = applyTable A (marginal w v) y := by
  exact GraphPruning.Proof.commute_step C A w h v y

theorem commute_power {X Y : Type*} [Fintype X] [Fintype Y] (C : ClockTable X) (A : ClockTable Y)
    (w : Y → X → ℝ) (h : intertwines C A w) (v : X → ℝ) (k : ℕ) :
    marginal w (iterateTable C v k) = iterateTable A (marginal w v) k := by
  exact GraphPruning.Proof.commute_power C A w h v k

theorem survival_mass {X Y : Type*} [Fintype X] [Fintype Y] (C : ClockTable X) (A : ClockTable Y)
    (w : Y → X → ℝ) (h : intertwines C A w) (v : X → ℝ) (k : ℕ) (t : ℝ) (y : Y) :
    marginal w (certified C v k t) y = certified A (marginal w v) k t y := by
  exact GraphPruning.Proof.survival_mass C A w h v k t y

theorem retention (x a d y b : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hl : x ≤ y)
    (hr : y-x ≤ b-a) (hu : b-a ≤ d) (hb : 0 < b) :
    x / (a+d) ≤ y / b ∧ y / b ≤ (x+d) / (a+d) ∧
    (x+d) / (a+d) - x / (a+d) = d / (a+d) := by
  exact GraphPruning.Proof.retention x a d y b hx hxa hl hr hu hb

theorem missing_mass {X : Type*} [Fintype X] (l p : X → ℝ)
    (h : ∀ i, 0 ≤ l i ∧ l i ≤ p i) (ht : ∑ i, p i = 1)
    (s a : Finset X) (hsub : s ⊆ a) (ha : 0 < ∑ i ∈ a, p i) :
    let d := 1 - ∑ i, l i
    let b := ∑ i ∈ a, l i
    let y := (∑ i ∈ s, p i) / ∑ i ∈ a, p i
    let x := ∑ i ∈ s, l i
    x / (b+d) ≤ y ∧ y ≤ (x+d) / (b+d) ∧ (x+d)/(b+d)-x/(b+d) = d/(b+d) := by
  exact GraphPruning.Proof.missing_mass l p h ht s a hsub ha

theorem relative_width (x a d r : ℝ) (h : 0 < a+d) (hw : r*d ≤ x) :
    r * ((x+d)/(a+d) - x/(a+d)) ≤ x/(a+d) := by
  exact GraphPruning.Proof.relative_width x a d r h hw

theorem refine_cost (p x d r tail loss : ℝ) (hp : p ≤ x+d)
    (hr : 0 ≤ r) (hf : x < r*d) (hd : d ≤ tail+loss) :
    (2 * loss < d → p < (r+1)*(2*tail)) ∧
    (d ≤ 2 * loss → p < (r+1)*(2*loss)) := by
  exact GraphPruning.Proof.refine_cost p x d r tail loss hp hr hf hd

theorem refine_limit (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r)
    (tail loss : ℕ → ℝ) (ht : Tendsto tail atTop (𝓝 0)) (hl : Tendsto loss atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ K w : ℕ, ∀ x d : ℝ, p ≤ x+d → x < r*d → d ≤ tail K + loss w →
      (2 * loss w < d → K < N) ∧ (d ≤ 2 * loss w → w < N) := by
  exact GraphPruning.Proof.refine_limit p r hp hr tail loss ht hl

theorem yule_loss_limit (n : ℕ) (q E : ℝ) (h : 0 < q) :
    Tendsto (fun K : ℕ => (2:ℝ)^n / (1+q/2)^K) atTop (𝓝 0) ∧
      Tendsto (fun w : ℕ => E / (2:ℝ)^w) atTop (𝓝 0) := by
  exact GraphPruning.Proof.yule_loss_limit n q E h

theorem multilocus {I : Type*} [Fintype I] (low trueP high : I → ℝ) (ε : ℝ)
    (h : ∀ i, 0 ≤ low i ∧ low i ≤ trueP i ∧ trueP i ≤ high i ∧
      high i ≤ (1+ε)*low i) :
    (∏ i, low i) ≤ (∏ i, trueP i) ∧ (∏ i, trueP i) ≤ (∏ i, high i) ∧
    (∏ i, high i) ≤ (1+ε)^Fintype.card I * ∏ i, low i := by
  exact GraphPruning.Proof.multilocus low trueP high ε h

theorem posterior_bounds (x₀ x x₁ y₀ y y₁ : ℝ)
    (hx : 0 ≤ x₀) (hy : 0 ≤ y₀)
    (ha : x₀ ≤ x ∧ x ≤ x₁) (hb : y₀ ≤ y ∧ y ≤ y₁)
    (hp : 0 < x₀ + y₀) :
    x₀/(x₀+y₁) ≤ x/(x+y) ∧ x/(x+y) ≤ x₁/(x₁+y₀) := by
  exact GraphPruning.Proof.posterior_bounds x₀ x x₁ y₀ y y₁ hx hy ha hb hp

theorem posterior_relative (l u a b g : ℝ)
    (hl : 0 ≤ l) (_ha : 0 ≤ a) (h : 0 < l+a)
    (hl' : l ≤ u) (ha' : a ≤ b) (hu : u ≤ g*l) (hb : b ≤ g*a) (hg : 1 ≤ g) :
    u/(u+a) ≤ g^2 * (l/(l+b)) := by
  exact GraphPruning.Proof.posterior_relative l u a b g hl _ha h hl' ha' hu hb hg

end GraphPruning
