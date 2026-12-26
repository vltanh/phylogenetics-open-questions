module
public import ClockRegions.Defs
public import ClockRegions.Problem
public import ClockRegions.Independent
public import ClockRegions.Patches
public import ClockRegions.Long
public section

namespace ClockRegionsChallenge
open ClockRegions Finset Filter Topology
open scoped Classical

section
theorem inverse_iff (b d : ℝ) (I : MatchInterval)
    (hb : 0 < b ∧ b < 1) (hd : 0 ≤ d) (hI : I.Valid) :
    optionalContains (invert b I) d ↔ I.Contains (matchProbability b d) := by
  sorry
end

section
theorem inverse_valid (b : ℝ) (I : MatchInterval) (J : DistanceInterval)
    (hb : 0 < b ∧ b < 1) (hI : I.Valid) (eq : invert b I = some J) : J.Valid := by
  sorry
end

section
theorem eliminate_rate {P : Type*} [Fintype P] (a : P → ℝ) (I : P → DistanceInterval)
    (ha : ∀ p : P, 0 ≤ a p) (hI : ∀ p : P, (I p).Valid) :
    positiveRateExists a I ↔ linearBounds a I := by
  sorry
end

section
theorem coverage_bound {L V P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (T : TreeChart V P) (h : V → ℝ) (b rates : L → ℝ)
    (I : D → L → P → MatchInterval) (mass : D → ℝ) (errors : L → P → ℝ) (α : ℝ)
    (hmass : ∀ d : D, 0 ≤ mass d) (htotal : (∑ d : D, mass d) = 1)
    (hmarginal : ∀ (j : L) (p : P),
      eventMass mass (fun d =>
        ¬ (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
        ≤ errors j p)
    (hbudget : (∑ j : L, ∑ p : P, errors j p) ≤ α)
    (membership : ∀ d, (∀ j p, (I d j p).Contains
      (matchProbability (b j) (rates j * T.pairAges h p))) → JointRegion T h b (I d)) :
    1 - α ≤ eventMass mass (fun d => JointRegion T h b (I d)) := by
  sorry
end

section
theorem joint_membership {L V P : Type*} [Fintype P]
    (T : TreeChart V P) (h : V → ℝ) (b : L → ℝ) (I : L → P → MatchInterval)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hI : ∀ (j : L) (p : P), (I j p).Valid) :
    JointRegion T h b I ↔
      T.WellAged h ∧ ∀ j : L, ∃ r : ℝ, 0 < r ∧
        ∀ p : P, (I j p).Contains (matchProbability (b j) (r * T.pairAges h p)) := by
  sorry
end

section
theorem joint_coverage {L V P D : Type*} [Fintype L] [Fintype P] [Fintype D]
    (T : TreeChart V P) (h : V → ℝ) (b rates : L → ℝ)
    (I : D → L → P → MatchInterval) (mass : D → ℝ) (errors : L → P → ℝ) (α : ℝ)
    (hh : T.WellAged h)
    (hb : ∀ j : L, 0 < b j ∧ b j < 1)
    (hr : ∀ j : L, 0 < rates j)
    (hI : ∀ (d : D) (j : L) (p : P), (I d j p).Valid)
    (hmass : ∀ d : D, 0 ≤ mass d) (htotal : (∑ d : D, mass d) = 1)
    (hmarginal : ∀ (j : L) (p : P),
      eventMass mass (fun d =>
        ¬ (I d j p).Contains (matchProbability (b j) (rates j * T.pairAges h p)))
        ≤ errors j p)
    (hbudget : (∑ j : L, ∑ p : P, errors j p) ≤ α) :
    1 - α ≤ eventMass mass (fun d => JointRegion T h b (I d)) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem affinity_test (p q : X → ℝ) (hp : law p) (hq : law q) (E : X → Prop) :
    affinity p q ≤ Real.sqrt (eventMass p E) + Real.sqrt (eventMass q (fun x => ¬ E x)) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem necessary (A B : Family X) (r : ℝ) (E : X → Prop) (err : errors A B r E) :
    AffBound A B (2 * Real.sqrt r) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem direction (p q v : X → ℝ) (hp : ∀ x, 0 < p x)
    (hmax : ∀ t : ℝ, 0 < t → t < 1 →
      affinity (fun x => (1-t)*p x + t*v x) q ≤ affinity p q) :
    expect v (weight p q) ≤ affinity p q := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem perturbation (p q : X → ℝ) (hp : law p) (hq : law q) (d : ℝ) (hd : 0 ≤ d) :
    affinity (addNoise d p) (addNoise d q) ≤
    affinity p q + Fintype.card X * (2*d+d^2) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem small_noise (ε : ℝ) (pos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ Fintype.card X * (2*d+d^2) ≤ ε := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem positive_shift (A : Family X) (d : ℝ) (pos : 0 < d)
    (p : X → ℝ) (hp : p ∈ A.laws) (x : X) : 0 < addNoise d p x := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem maximize (A B : Family X) (d : ℝ) :
    ∃ p ∈ A.laws, ∃ q ∈ B.laws,
    ∀ u ∈ A.laws, ∀ v ∈ B.laws,
      affinity (addNoise d u) (addNoise d v) ≤ affinity (addNoise d p) (addNoise d q) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem reverse_affinity (p q : X → ℝ) : affinity p q = affinity q p := by
  sorry
end

section
variable {X : Type} [Fintype X]
omit [Fintype X] in
theorem weight_bound (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (x : X) :
    0 < weight p q x ∧ weight p q x * weight q p x = 1 := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem compare_weights (A B : Family X) (r : ℝ) (g h : X → ℝ)
    (a : supported A g r) (b : supported B h r)
    (prod : ∀ x, 0 < g x ∧ g x * h x = 1) :
    errors A B r (fun x => 1 ≤ g x) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem support_one (A : Family X) (p q : X → ℝ) (hp : p ∈ A.laws)
    (d : ℝ) (hd : 0 < d)
    (best : ∀ v ∈ A.laws, affinity (addNoise d v) q ≤ affinity (addNoise d p) q) :
    supported A (weight (addNoise d p) q) (affinity (addNoise d p) q) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem certificates (A B : Family X) (r ε : ℝ) (bound : AffBound A B r)
    (pos : 0 < ε) :
    ∃ g h : X → ℝ, supported A g (r+ε) ∧ supported B h (r+ε) ∧
      ∀ x, 0 < g x ∧ g x * h x = 1 := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem sufficient (A B : Family X) (r ε : ℝ) (bound : AffBound A B r)
    (pos : 0 < ε) : ∃ E, errors A B (r+ε) E := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem separate (A B : Family X) (r : ℝ) (bound : AffBound A B r) :
    ∃ E, errors A B r E := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
theorem monotone_mass (p : X → ℝ) (hp : law p) (E F : X → Prop)
    (sub : ∀ x, E x → F x) : eventMass p E ≤ eventMass p F := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
theorem finite_union (p : X → ℝ) (hp : law p) (E : I → X → Prop) (r : ℝ)
    (bound : ∀ i, eventMass p (E i) ≤ r) :
    eventMass p (fun x => ∃ i, E i x) ≤ Fintype.card I * r := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
omit [Fintype I] in
theorem necessary_regions (A : I → Family X) (far : I → I → Prop) (r : ℝ)
    (h : admits A far r) : apart A far (2 * Real.sqrt r) := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
theorem build_regions [LinearOrder I] (A : I → Family X) (far : I → I → Prop)
    (sym : ∀ i j, far i j → far j i) (irrefl : ∀ i, ¬ far i i)
    (r : ℝ) (nn : 0 ≤ r) (h : apart A far r) : admits A far (Fintype.card I * r) := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
theorem criterion [LinearOrder I] (D : ℕ → Type) [∀ n, Fintype (D n)]
    (A : ∀ n, I → Family (D n)) (far : I → I → Prop)
    (sym : ∀ i j, far i j → far j i) (irrefl : ∀ i, ¬ far i i) :
    existsRegions D A far ↔ identifiable D A far := by
  sorry
end

section
variable {I : Type} [Fintype I]
variable {X : Type} [Fintype X]
omit [Fintype I] [Fintype X] in
theorem diameter {Θ : Type} [PseudoMetricSpace Θ] (S : I → Set Θ) (far : I → I → Prop)
    (keep : I → X → Prop) (good : compatible far keep) (δ : ℝ)
    (small : ∀ i j, ¬ far i j → ∀ a ∈ S i, ∀ b ∈ S j, dist a b ≤ δ)
    (x : X) (a b : Θ) (ha : ∃ i, keep i x ∧ a ∈ S i) (hb : ∃ j, keep j x ∧ b ∈ S j) :
    dist a b ≤ δ := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem extend_expect (S : Set (X → ℝ)) (f : X → ℝ) (r : ℝ)
    (h : ∀ p ∈ S, expect p f ≤ r) (q : X → ℝ) (hq : q ∈ closure (convexHull ℝ S)) :
    expect q f ≤ r := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem extend_event (S : Set (X → ℝ)) (E : X → Prop) (r : ℝ)
    (h : ∀ p ∈ S, eventMass p E ≤ r) (q : X → ℝ) (hq : q ∈ closure (convexHull ℝ S)) :
    eventMass q E ≤ r := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem dual_bound (p q g h : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < g x ∧ g x * h x = 1) (r : ℝ)
    (u : expect p g ≤ r) (v : expect q h ≤ r) : affinity p q ≤ r := by
  sorry
end

section
variable {X : Type} [Fintype X]
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
theorem tensor_expect (p g : ∀ i, D i → ℝ) :
    expect (fun x : ∀ i, D i => ∏ i, p i (x i)) (fun x => ∏ i, g i (x i)) =
      ∏ i, expect (p i) (g i) := by
  sorry
end

section
variable {X : Type} [Fintype X]
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
theorem tensor_affinity (p q : ∀ i, D i → ℝ) (hp : ∀ i, law (p i)) (hq : ∀ i, law (q i)) :
    affinity (fun x : ∀ i, D i => ∏ i, p i (x i)) (fun x => ∏ i, q i (x i)) =
      ∏ i, affinity (p i) (q i) := by
  sorry
end

section
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
theorem product_support (A : ∀ i, Family (D i)) (r : I → ℝ)
    (g : ∀ i, D i → ℝ) (pos : ∀ i x, 0 < g i x)
    (sup : ∀ i, supported (A i) (g i) (r i))
    (p : (∀ i, D i) → ℝ) (hp : p ∈ closure (convexHull ℝ (products A))) :
    expect p (fun x => ∏ i, g i (x i)) ≤ ∏ i, r i := by
  sorry
end

section
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
theorem factor (A B : ∀ i, Family (D i)) (r : I → ℝ)
    (each : ∀ i, AffBound (A i) (B i) (r i))
    (p q : (∀ i, D i) → ℝ) (hp : law p) (hq : law q)
    (ha : p ∈ closure (convexHull ℝ (products A)))
    (hb : q ∈ closure (convexHull ℝ (products B))) : affinity p q ≤ ∏ i, r i := by
  sorry
end

section
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
theorem attain_product (A B : ∀ i, Family (D i)) (r : I → ℝ)
    (attain : ∀ i, ∃ p ∈ (A i).laws, ∃ q ∈ (B i).laws, affinity p q = r i) :
    ∃ p ∈ products A, ∃ q ∈ products B, affinity p q = ∏ i, r i := by
  sorry
end

section
variable {Θ : Type} [PseudoMetricSpace Θ] {X : Type} [Fintype X]
variable {D : ℕ → Type} [∀ n, Fintype (D n)]
omit [PseudoMetricSpace Θ] in
theorem pool_family (M : Model Θ X) (S : Set Θ) (ne : S.Nonempty) :
    ∃ A : Family X, A.laws = closure (convexHull ℝ (pool M S)) := by
  sorry
end

section
variable {Θ : Type} [PseudoMetricSpace Θ] {X : Type} [Fintype X]
variable {D : ℕ → Type} [∀ n, Fintype (D n)]
theorem shrinking_necessary (M : ∀ n, Model Θ (D n)) (h : shrinking M) :
    distinguishable M := by
  sorry
end

section
variable {Θ : Type} [PseudoMetricSpace Θ] {X : Type} [Fintype X]
variable {D : ℕ → Type} [∀ n, Fintype (D n)]
theorem metric_criterion (M : ∀ n, Model Θ (D n))
    (bounded : TotallyBounded (Set.univ : Set Θ)) :
    shrinking M ↔ distinguishable M := by
  sorry
end

section
variable {n : ℕ}
theorem entry_control (b R d e δ : ℝ) (hb : 0 < b ∧ b < 1) (hd : d ≤ R) (he : e ≤ R)
    (near : |matchProbability b d - matchProbability b e| ≤ δ) :
    |d-e| ≤ Real.exp R * δ / (1-b) := by
  sorry
end

section
variable {n : ℕ}
theorem age_control {P : Type} (a c : P → ℝ) (r s L δ : ℝ)
    (lo : 0 < L) (lr : L ≤ r) (ls : L ≤ s)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (xa : ∃ i, a i = 1) (xc : ∃ i, c i = 1)
    (near : ∀ i, |r*a i - s*c i| ≤ δ) :
    |r-s| ≤ δ ∧ ∀ i, |a i - c i| ≤ 2*δ/L := by
  sorry
end

section
theorem clip_bound (e z b : ℝ) (he : 0 < e) (hb : 0 < b ∧ b ≤ 1/2)
    (near : |z-b| ≤ e) :
    0 < clipped e z ∧ clipped e z ≤ 1/2 ∧ |clipped e z - b| ≤ e := by
  sorry
end

section
theorem shift (b c d : ℝ) (hd : 0 ≤ d) :
    |matchProbability b d - matchProbability c d| ≤ |b-c| := by
  sorry
end

section
theorem include_true {P : Type} (a Y : P → ℝ) (r L R b c e : ℝ)
    (lo : 0 < L) (rate : r ∈ Set.Icc L R) (nn : ∀ i, 0 ≤ a i)
    (close : |b-c| ≤ e) (fit : ∀ i, |Y i - matchProbability b (r * a i)| ≤ e) :
    limited L R c e Y a := by
  sorry
end

section
theorem narrow {P : Type} (a c Y : P → ℝ) (L R b e : ℝ)
    (lo : 0 < L) (hb : 0 < b ∧ b ≤ 1/2) (he : 0 < e)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (xa : ∃ i, a i = 1) (xc : ∃ i, c i = 1)
    (f : limited L R b e Y a) (g : limited L R b e Y c) :
    ∀ i, |a i - c i| ≤ 16 * Real.exp R * e / L := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem chebyshev (p Y : X → ℝ) (μ e v : ℝ) (hp : law p) (he : 0 < e)
    (momentBound : (∑ x, p x * (Y x - μ)^2) ≤ v) :
    eventMass p (fun x => e < |Y x - μ|) ≤ v / e^2 := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem simultaneous (p : X → ℝ) (Y : X → I → ℝ) (μ : I → ℝ) (e v : ℝ)
    (hp : law p) (he : 0 < e)
    (momentBound : ∀ i, (∑ x, p x * (Y x i - μ i)^2) ≤ v) :
    eventMass p (fun x => ¬ empiricalGood Y μ e x) ≤ Fintype.card I * (v / e^2) := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem bernoulli_variance (p : X → ℝ) (Y : I → X → ℝ) (μ : ℝ)
    (hp : law p) (binary : ∀ i x, Y i x = 0 ∨ Y i x = 1)
    (freq : ∀ i, (∑ x, p x * Y i x) = μ)
    (uncorrelated : ∀ i j, i ≠ j → (∑ x, p x * ((Y i x - μ)*(Y j x - μ))) = 0)
    (size : 0 < Fintype.card I) :
    (∑ x, p x * ((∑ i, Y i x) / Fintype.card I - μ)^2) ≤ 1/(4 * Fintype.card I) := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem uniform_collision (size : 0 < Fintype.card I) :
    (∑ _i : I, ((1:ℝ) / Fintype.card I)^2) = 1 / Fintype.card I := by
  sorry
end

section
variable {X I : Type} [Fintype X] [Fintype I]
theorem long_coverage (p : X → ℝ) (Y : X → Option I → ℝ) (a : I → ℝ)
    (r L R b e v : ℝ) (hp : law p) (he : 0 < e)
    (lo : 0 < L) (rate : r ∈ Set.Icc L R) (nn : ∀ i, 0 ≤ a i)
    (hb : 0 < b ∧ b ≤ 1/2)
    (mom : ∀ i : Option I, (∑ x, p x * (Y x i -
      i.elim b (fun k => matchProbability b (r * a k)))^2) ≤ v) :
    eventMass p (fun x => ¬ limited L R (clipped e (Y x none)) e (fun k => Y x (some k)) a) ≤
      Fintype.card (Option I) * (v / e^2) := by
  sorry
end

section
variable {n : ℕ}
theorem grid_entry (r h t : ℝ) (i j : Fin n → ℕ) (k a : Fin n) :
    nodes r h a ^ i k * sisters r h t a ^ j k =
      Real.exp (-r * degree i j t k) * basis i j h t k a := by
  sorry
end

section
variable {n : ℕ}
theorem grid_moment (r h t : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ) (k : Fin n) :
    moment w (nodes r h) (sisters r h t) (i k) (j k) =
      Real.exp (-r * degree i j t k) * (basis i j h t).mulVec w k := by
  sorry
end

section
variable {n : ℕ}
theorem distinct (i j : Fin n → ℕ) (t h : ℝ) (pos : 0 < h)
    (inj : Function.Injective (degree i j t)) : (basis i j h t).det ≠ 0 := by
  sorry
end

section
variable {n : ℕ}
theorem continuous_basis (i j : Fin n → ℕ) (h : ℝ) :
    Continuous (basis i j h) := by
  sorry
end

section
variable {n : ℕ}
theorem distinct_degrees (i j : Fin n → ℕ) (t : ℝ) (irr : Irrational t)
    (index : ∀ x y, i x = i y → j x = j y → x = y) :
    Function.Injective (degree i j t) := by
  sorry
end

section
variable {n : ℕ}
theorem sites (s a b r t : ℝ) :
    let y := Real.exp (-r*t/2)
    let z := Real.exp (-r*(2-t)/2)
    ((1+s*z)*(1+a*y)*(1+b*y)+(1-s*z)*(1-a*y)*(1-b*y))/16 =
      term ⟨1/8,(s*a+s*b)/8,(a*b)/8⟩ (Real.exp (-r)) (Real.exp (-r*t)) := by
  sorry
end

section
variable {n : ℕ}
theorem moving_basis (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (b : ℝ → Fin n → ℝ)
    (t : ℝ) (w : Fin n → ℝ) (hA : Continuous A) (hb : Continuous b)
    (det : (A t).det ≠ 0) (hw : ∀ k, 0 < w k) (eq : (A t).mulVec w = b t) :
    ∀ᶠ s in 𝓝 t, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ (A s).mulVec v = b s := by
  sorry
end

section
variable {n : ℕ}
theorem block_match (w x y v z u : Fin n → ℝ) (m : ℕ)
    (eq : ∀ i j, i+j ≤ m → moment w x y i j = moment v z u i j)
    (l : List Term) (len : l.length ≤ m) :
    (∑ k, w k * block l (x k) (y k)) = ∑ k, v k * block l (z k) (u k) := by
  sorry
end

section
variable {n : ℕ}
theorem nearby (r h t : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ)
    (pos : 0 < h) (hw : ∀ k, 0 < w k) (inj : Function.Injective (degree i j t)) :
    ∀ᶠ s in 𝓝 t, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ ∀ k,
      moment v (nodes r h) (sisters r h s) (i k) (j k) =
        moment w (nodes r h) (sisters r h t) (i k) (j k) := by
  sorry
end

section
variable {n : ℕ}
theorem indistinguishable (r h t b : ℝ) (i j : Fin n → ℕ) (w : Fin n → ℝ)
    (pos : 0 < h) (hw : ∀ k, 0 < w k) (one : ∑ k, w k = 1) (right : t < b)
    (inj : Function.Injective (degree i j t)) (m : ℕ)
    (covers : ∀ a c : ℕ, a+c ≤ m → ∃ k, i k = a ∧ j k = c) :
    ∃ s ∈ Set.Ioo t b, ∃ v : Fin n → ℝ, (∀ k, 0 < v k) ∧ (∑ k, v k = 1) ∧
      ∀ l : List Term, l.length ≤ m →
        (∑ k, v k * block l (nodes r h k) (sisters r h s k)) =
          ∑ k, w k * block l (nodes r h k) (sisters r h t k) := by
  sorry
end

section
variable {n : ℕ}
theorem ambiguity (a b r h : ℝ) (age : a < b) (pos : 0 < h) (m : ℕ) :
    let n := Fintype.card (Fin (m+1) × Fin (m+1))
    ∃ t s : ℝ, a < t ∧ t < s ∧ s < b ∧
      ∃ w v : Fin n → ℝ, law w ∧ law v ∧
        ∀ l : List Term, l.length ≤ m →
          (∑ k, v k * block l (nodes r h k) (sisters r h s k)) =
          ∑ k, w k * block l (nodes r h k) (sisters r h t k) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem common_law (S T : Set (X → ℝ)) (p : X → ℝ) (hp : law p)
    (s : p ∈ closure (convexHull ℝ S)) (t : p ∈ closure (convexHull ℝ T))
    (E : X → Prop) (r : ℝ)
    (left : ∀ q ∈ S, eventMass q E ≤ r)
    (right : ∀ q ∈ T, eventMass q (fun x => ¬ E x) ≤ r) :
    1/2 ≤ r := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem overlap (p q : X → ℝ) (hp : law p) (hq : law q) :
    affinity p q ≤ 1 ∧ (affinity p q = 1 ↔ p = q) := by
  sorry
end

section
variable {X : Type} [Fintype X]
variable {I K : Type} [Fintype I] [Fintype K]
omit [Fintype X] in
theorem mix_product (w : K → ℝ) (hw : law w) (F : I → X → K → ℝ)
    (S : Set (X → ℝ)) (all : ∀ k : I → K, (fun x => ∏ i, F i x (k i)) ∈ S) :
    (fun x => ∏ i, ∑ k, w k * F i x k) ∈ convexHull ℝ S := by
  sorry
end

section
variable {X : Type} [Fintype X]
variable {I K : Type} [Fintype I] [Fintype K]
theorem bounded_blocks (a b r h : ℝ) (age : a < b) (pos : 0 < h) (m : ℕ) :
    let n := Fintype.card (Fin (m+1) × Fin (m+1))
    ∃ t s : ℝ, a < t ∧ t < s ∧ s < b ∧
      ∀ (F : I → X → List Term), (∀ i x, (F i x).length ≤ m) →
      ∀ (S T : Set (X → ℝ)),
      (∀ k : I → Fin n, (fun x => ∏ i,
         block (F i x) (nodes r h (k i)) (sisters r h t (k i))) ∈ S) →
      (∀ k : I → Fin n, (fun x => ∏ i,
         block (F i x) (nodes r h (k i)) (sisters r h s (k i))) ∈ T) →
      (∀ p ∈ S, law p) →
      ∀ (E : X → Prop) (u : ℝ), (∀ p ∈ S, eventMass p E ≤ u) →
        (∀ q ∈ T, eventMass q (fun x => ¬ E x) ≤ u) → 1/2 ≤ u := by
  sorry
end

end ClockRegionsChallenge
