module
public import JointNeutrality.Scores
public section

namespace JointNeutralityChallenge
open JointNeutrality Finset
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem all_loci (t : ℝ) (ht : 1 < t) :
    grouped (separateLoci 1) (separateLoci t) ∧
    (separateLoci t).a = (separateLoci t).e := by
  sorry

theorem all_sequence (t : ℝ) (ht : 1 < t) :
    severe (sequence 1) (sequence t) ∧ grouped (sequence 1) (sequence t) := by
  sorry

theorem all_sisters (t : ℝ) (ht : 1 < t) :
    severe (sisters 1) (sisters t) ∧ grouped (sisters 1) (sisters t) := by
  sorry

theorem robust_sisters (t : ℝ) (ht : 4 ≤ t) :
    41 * ((sisters t).a + (sisters t).e) < 50 * (sisters t).a := by
  sorry

theorem fractional (p q : Scores)
    (pa : 0 < p.a) (pe : 0 < p.e) (qa : 0 < q.a) (qe : 0 < q.e)
    (win : severe p q) :
    p.a / (p.a+p.e) < q.a / (q.a+q.e) ∧
    (q.a+q.e)/(p.a+p.e) < q.a/p.a := by
  sorry

theorem mean_mix (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) :
    mean (mix w K) f = mean w (pushed K f) := by
  sorry

theorem law_mix (w : I → ℝ) (K : I → X → ℝ) (hw : law w) (hk : ∀ i, law (K i)) :
    law (mix w K) := by
  sorry

theorem mix_level (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (size : ∀ i, mean (K i) f ≤ α) : mean (mix w K) f ≤ α := by
  sorry

theorem collapse (p : X → ℝ) (stat : X → Y) (f : Y → ℝ) :
    mean p (f ∘ stat) = mean (marginal p stat) f := by
  sorry

theorem blind (p q : X → ℝ) (stat : X → Y) (eq : marginal p stat = marginal q stat)
    (f : Y → ℝ) : mean q (f ∘ stat) = mean p (f ∘ stat) := by
  sorry

theorem law_cond (p : X → ℝ) (D : X → Prop) (nn : ∀ x, 0 ≤ p x)
    (pos : 0 < eventMass p D) : law (conditional p D) := by
  sorry

theorem restrict_mean (p f : X → ℝ) (D : X → Prop) :
    mean (conditional p D) f = (∑ x with D x, p x * f x) / eventMass p D := by
  sorry

theorem cancel (p : X → ℝ) (D : X → Prop) (c : ℝ) (hc : 0 < c) :
    conditional (fun x => c * p x) D = conditional p D := by
  sorry

theorem cutoff (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c, (∃ x, s x = c) ∧ tails p s c ≤ α ∧ α < tails p s c + ties p s c := by
  sorry

theorem size_test (p s : X → ℝ) (c r : ℝ) :
    mean p (test s c r) = tails p s c + r * ties p s c := by
  sorry

theorem calibrate (p s : X → ℝ) (hp : law p) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r, (∃ x, s x = c) ∧ threshold s (test s c r) c ∧ mean p (test s c r) = α := by
  sorry

theorem optimal (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g ≤ mean q f := by
  sorry

theorem equality (p q f g : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (hg : rule g) (size : mean p g ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0) :
    mean q g = mean q f ↔
      k * mean p g = k * mean p f ∧ ∀ x, q x ≠ k * p x → g x = f x := by
  sorry

omit [Fintype Y] in
theorem crossing (p q f : X → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hf : rule f) (stat : X → Y) (b : Y → ℝ) (hg : rule (b ∘ stat))
    (size : mean p (b ∘ stat) ≤ mean p f)
    (high : ∀ x, k * p x < q x → f x = 1)
    (low : ∀ x, q x < k * p x → f x = 0)
    (x y : X) (same : stat x = stat y) (large : k * p x < q x)
    (small : q y < k * p y) :
    mean q (b ∘ stat) < mean q f := by
  sorry

theorem two_rates (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1) :
    0 ≤ miss α u ∧ miss α u < hit α u ∧ hit α u ≤ 1 ∧
    payoff u (hit α u) (miss α u) = α := by
  sorry

theorem sharp (α u q a b : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u)
    (hv : u < 1) (alt : u ≤ q) (upper : q ≤ 1)
    (a1 : a ≤ 1) (b0 : 0 ≤ b) (size : payoff u a b ≤ α) :
    payoff q a b ≤ payoff q (hit α u) (miss α u) := by
  sorry

theorem event_identity (p : X → ℝ) (hp : law p) (D : X → Prop) (α u : ℝ) :
    mean p (eventRule D α u) = payoff (eventMass p D) (hit α u) (miss α u) := by
  sorry

theorem robust (p q : X → ℝ) (hp : law p) (hq : law q) (D : X → Prop)
    (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1)
    (bound : eventMass p D ≤ u) (alt : u < eventMass q D) :
    rule (eventRule D α u) ∧ mean p (eventRule D α u) ≤ α ∧
    α < mean q (eventRule D α u) := by
  sorry

theorem best_score (p q s f : X → ℝ) (c k : ℝ) (hk : 0 ≤ k)
    (hf : threshold s f c)
    (order : ∀ x, (c < s x ∨ k * p x ≥ q x) ∧ (s x < c ∨ q x ≥ k * p x))
    (g : X → ℝ) (hg : rule g) (size : mean p g ≤ mean p f) :
    mean q g ≤ mean q f := by
  sorry

theorem most_powerful (p q s : X → ℝ) (hp : law p) (nn : ∀ x, 0 ≤ s x)
    (ratio : ∀ x, q x = s x * p x) (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r, threshold s (test s c r) c ∧ mean p (test s c r) = α ∧
      ∀ g, rule g → mean p g ≤ α → mean q g ≤ mean q (test s c r) := by
  sorry

theorem coarse_bound (p q : X → ℝ) (stat : X → Y) (b : Y → ℝ) (hb : rule b)
    (R α : ℝ) (nn : 0 ≤ R) (size : mean p (b ∘ stat) ≤ α)
    (maxRatio : ∀ y, marginal q stat y ≤ R * marginal p stat y) :
    mean q (b ∘ stat) ≤ R * α := by
  sorry

theorem selected_event (p q : X → ℝ) (D : X → Prop) (α : ℝ) (ha : 0 < α)
    (room : α ≤ eventMass p D) (R : ℝ) (nn : 0 ≤ R)
    (high : ∀ x, D x → q x = R * p x) (upper : ∀ x, q x ≤ R * p x) :
    ∃ f, rule f ∧ mean p f = α ∧ mean q f = R * α ∧
      ∀ g, rule g → mean p g ≤ α → mean q g ≤ mean q f := by
  sorry

theorem ewens (n : X → I → ℕ) (h : ∀ x i, 0 < n x i) (x₀ : X) :
    law (prior n) := by
  sorry

theorem joint_null (n : X → I → ℕ) (h : ∀ x i, 0 < n x i) (x₀ : X)
    (K : X → Y → ℝ) (hk : ∀ x, law (K x)) (D : Y → Prop)
    (pos : 0 < eventMass (mix (prior n) K) D) :
    law (conditional (mix (prior n) K) D) := by
  sorry

theorem predictive (n : X → I → ℕ) (K : X → Y → ℝ) (D : Y → Prop)
    (f : Y → ℝ) :
    mean (conditional (mix (prior n) K) D) f =
      (∑ x, prior n x * ∑ y with D y, K x y * f y) /
      (∑ x, prior n x * eventMass (K x) D) := by
  sorry

theorem conditional_bound (w : I → ℝ) (K : I → X → ℝ) (D : X → Prop) (f : X → ℝ)
    (u : ℝ) (hw : ∀ i, 0 ≤ w i) (pos : 0 < eventMass (mix w K) D)
    (bound : ∀ i, (∑ x with D x, K i x * f x) ≤ u * eventMass (K i) D) :
    mean (conditional (mix w K) D) f ≤ u := by
  sorry

theorem hidden_parent (left middle right : ℝ) (p : ℝ)
    (a : 0 ≤ left) (b : 0 ≤ middle) (c : 0 ≤ right)
    (one : left + middle + right = 1)
    (eq : p = left * ((9/10)^2+(1/10)^2) + middle * (2*(1/2)^2) +
      right * ((1/10)^2+(9/10)^2)) : 1/2 ≤ p ∧ p ≤ 41/50 := by
  sorry

theorem event_gap (p q : X → ℝ) (hp : law p) (hq : law q) (D : X → Prop)
    (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1)
    (bound : eventMass p D ≤ u) (alt : u < eventMass q D)
    (stat : X → Y) (eq : marginal p stat = marginal q stat)
    (b : Y → ℝ) (size : mean p (b ∘ stat) ≤ α) :
    mean p (eventRule D α u) ≤ α ∧ mean q (b ∘ stat) < mean q (eventRule D α u) := by
  sorry

theorem impossible (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (valid : ∀ i, mean (K i) f ≤ α)
    (q : X → ℝ) (eq : q = mix w K) : mean q f ≤ α := by
  sorry

theorem spatial_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells spatial t = if t = 1 then ⟨1240/4091,924/4091,924/4091,531/4091,472/4091⟩
    else ⟨943040405155528193/1781750589089300371,297985756126824723/1781750589089300371,
         297985756126824723/1781750589089300371,128508708536535564/1781750589089300371,
         114229963143587168/1781750589089300371⟩ := by
  sorry

theorem spatial_power :
    let p := cells spatial 1
    let q := cells spatial 4
    p.total = 1 ∧ q.total = 1 ∧ wins p q ∧ savings p q ∧
      p.same / both p = 155/214 ∧ 41/50 < q.same / both q := by
  sorry

theorem serial_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells serial t = if t = 1 then ⟨18/43,9/43,8/43,6/43,2/43⟩
    else ⟨3618095625/6258430978,376745625/3129215489,1165774337/6258430978,
         205724883/3129215489,154810000/3129215489⟩ := by
  sorry

theorem serial_power :
    let p := cells serial 1
    let q := cells serial 4
    p.total = 1 ∧ q.total = 1 ∧ wins p q ∧ savings p q ∧
      p.same / both p = 9/10 ∧ 9/10 < q.same / both q := by
  sorry

theorem loci_law (t : ℚ) (h : t = 1 ∨ t = 4) :
    cells loci t = if t = 1 then ⟨32/121,24/121,24/121,9/121,32/121⟩
    else ⟨289/800,51/400,51/400,9/400,289/800⟩ := by
  sorry

theorem loci_power :
    let p := cells loci 1
    let q := cells loci 4
    p.total = 1 ∧ q.total = 1 ∧ p.same = p.diff ∧ q.same = q.diff ∧ savings p q := by
  sorry

theorem scale_ratio (v x r : ℝ) (pos : 0 < v) :
    (v*x) / Real.sqrt (v^2*r) = x / Real.sqrt r := by
  sorry

theorem reference_scale (v x : ℝ) (z : I → ℝ) (pos : 0 < v) :
    (v*x) / Real.sqrt ((∑ i, (v*z i)^2) / (Fintype.card I : ℝ)) =
      x / Real.sqrt ((∑ i, (z i)^2) / (Fintype.card I : ℝ)) := by
  sorry

theorem common_founder (P : I → X → ℝ) (w : I → ℝ) (p : X → ℝ)
    (one : ∑ i, w i = 1) (same : ∀ i x, P i x = p x)
    (W : (I × X) → (I × X) → ℝ) :
    let d := fun a : I × X => P a.1 a.2 - ∑ i, w i * P i a.2
    (∑ a, ∑ b, d a * W a b * d b) = 0 := by
  sorry

theorem shared_scale (μ ν A B k : ℝ) :
    (k * μ * A) * (ν * B) - (ν * A) * (μ * B) =
      (k-1) * μ * ν * A * B := by
  sorry

theorem independent (p : X → ℝ) (q : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    mean (fun z : X × Y => p z.1 * q z.2) (fun z => f z.1 * g z.2) =
      mean p f * mean q g := by
  sorry

theorem reference_choice (w : I → ℝ) (K : I → X → ℝ) (f : X → ℝ) (α : ℝ)
    (hw : law w) (exactSize : ∀ i, mean (K i) f = α) : mean (mix w K) f = α := by
  sorry

theorem monotone_score (p s f : X → ℝ) (hp : law p) (c : ℝ)
    (hf : threshold s f c) (w : ℝ → ℝ) (pos : 0 ≤ w c) (inc : Monotone w)
    (g : X → ℝ) (hg : rule g) (size : mean p g ≤ mean p f) :
    mean (fun x => w (s x) * p x) g ≤ mean (fun x => w (s x) * p x) f := by
  sorry

theorem matched (p s : I → X → ℝ) (hp : ∀ i, law (p i))
    (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    ∃ c r : I → ℝ, (∀ i, threshold (s i) (test (s i) (c i) (r i)) (c i)) ∧
      (∀ i, mean (p i) (test (s i) (c i) (r i)) = α) ∧
      ∀ a : I → ℝ, law a → mean a (fun i => mean (p i) (test (s i) (c i) (r i))) = α := by
  sorry

theorem conditional_gain (q : I → X → ℝ) (a : I → ℝ) (ha : law a)
    (f g : I → X → ℝ) (ge : ∀ i, mean (q i) (g i) ≤ mean (q i) (f i))
    (i : I) (hi : 0 < a i) (localGain : mean (q i) (g i) < mean (q i) (f i)) :
    mean a (fun j => mean (q j) (g j)) < mean a (fun j => mean (q j) (f j)) := by
  sorry

omit [Fintype Y] in
theorem separation (p q s : X → ℝ) (hp : law p) (ratio : ∀ x, q x = s x * p x)
    (stat : X → Y) (x y : X) (same : stat x = stat y)
    (px : 0 < p x) (py : 0 < p y) (lo : 0 ≤ s y) (gap : s y < s x) :
    ∃ f, rule f ∧ 0 < mean p f ∧ mean p f < 1 ∧
      ∀ b : Y → ℝ, rule (b ∘ stat) → mean p (b ∘ stat) ≤ mean p f →
        mean q (b ∘ stat) < mean q f := by
  sorry

end JointNeutralityChallenge
