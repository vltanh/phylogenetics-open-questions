module

public import FullTripletDP

@[expose] public section

namespace FullTripletDPChallenge
open FullTripletDP
open scoped Classical

theorem choose2_add (m n : ℕ) :
    choose2 (m + n) = choose2 m + choose2 n + m * n := by
  exact FullTripletDP.choose2_add m n

theorem choose3_add (m n : ℕ) :
    choose3 (m + n) = choose3 m + choose3 n + choose2 m * n + m * choose2 n := by
  exact FullTripletDP.choose3_add m n

theorem pairs_partition (xs : List ℕ) :
    choose2 xs.sum = (xs.map choose2).sum + pairMass xs := by
  exact FullTripletDP.pairs_partition xs

theorem compositional_count (c : Multiplicities) (xs : List Side) :
    rawCount c xs = choose3 (massTotal xs) + extraCount c xs := by
  exact FullTripletDP.compositional_count c xs

theorem sides_separate (c : Multiplicities) (diagonal : ∀ a, c.two a a = 0)
    (xs : List Side) :
    extraCount c xs = sideSum Side.gain xs + rowTerm c xs + thirdExtra c xs := by
  exact FullTripletDP.sides_separate c diagonal xs

theorem side_score_moment (E : ℕ → ℕ) (B : ℕ) (xs : List ℕ) :
    sideScore E B xs = (xs.map E).sum + B * pairMass xs := by
  exact FullTripletDP.side_score_moment E B xs

theorem probe_graph_certificate :
    probes.all probeShape = true ∧ probes.all probeSwitchings = true := by
  exact FullTripletDP.probe_graph_certificate

theorem coefficient_certificate : probes.map probeTable = expectedTables := by
  exact FullTripletDP.coefficient_certificate

theorem block_count (g : Block) :
    rawCount (tableAt g.index) g.sides = choose3 g.size + g.excess := by
  exact FullTripletDP.block_count g

theorem plans_iff (n : ℕ) (p : LinkPlan) :
    p ∈ plans n ↔ p.a + p.b + p.c + p.d = n ∧ 0 < p.d ∧ p.d < n := by
  exact FullTripletDP.plans_iff n p

theorem best_recurrence (n : ℕ) :
    best n = (plans n).sup fun p => link p.a p.b p.c p.d + best p.d := by
  exact FullTripletDP.best_recurrence n

theorem best_upper (a b c d : ℕ) (spread : 0 < a + b + c) (pos : 0 < d) :
    link a b c d + best d ≤ best (a + b + c + d) := by
  exact FullTripletDP.best_upper a b c d spread pos

theorem best_witness (n : ℕ) (h : 2 ≤ n) :
    ∃ a b c d, a + b + c + d = n ∧ 0 < d ∧ d < n ∧
      best n = link a b c d + best d := by
  exact FullTripletDP.best_witness n h

theorem best_bound (n : ℕ) : best n ≤ 2 * choose3 n := by
  exact FullTripletDP.best_bound n

theorem best_strict (n : ℕ) (h : 2 ≤ n) : best n < best (n + 1) := by
  exact FullTripletDP.best_strict n h

theorem best_mono : Monotone best := by
  exact FullTripletDP.best_mono

theorem best_chain (n : ℕ) (pos : 0 < n) : Chain n (best n) := by
  exact FullTripletDP.best_chain n pos

theorem mass_append (x y : Arm) : mass (x ++ y) = mass x + mass y := by
  exact FullTripletDP.mass_append x y

theorem gains_append (x y : Arm) : gains (x ++ y) = gains x + gains y := by
  exact FullTripletDP.gains_append x y

theorem pairs_append (x y : Arm) :
    pairs (x ++ y) = pairs x + pairs y + mass x * mass y := by
  exact FullTripletDP.pairs_append x y

theorem pairs_perm (x y : Arm) (h : x.Perm y) : pairs x = pairs y := by
  exact FullTripletDP.pairs_perm x y h

theorem leaves_stats (s : ℕ) :
    mass (leaves s) = s ∧ gains (leaves s) = 0 ∧ pairs (leaves s) = choose2 s := by
  exact FullTripletDP.leaves_stats s

theorem fold_size (g : Block) : g.fold.size = g.size := by
  exact FullTripletDP.fold_size g

theorem fold_perm (g : Block) : g.children.Perm g.fold.bag := by
  exact FullTripletDP.fold_perm g

theorem fold_gain (g : Block) : g.fold.value = g.excess + g.margin := by
  exact FullTripletDP.fold_gain g

theorem exchange (f : Frame) (u : Bud) (hu : u ∈ f.bag) (hw : f.w.1 ≤ u.1) :
    ∃ g : Frame, g.w = u ∧ f.bag.Perm g.bag ∧ f.value ≤ g.value := by
  exact FullTripletDP.exchange f u hu hw

theorem bag_size (f : Frame) : mass f.bag = f.size := by
  exact FullTripletDP.bag_size f

theorem settle (f : Frame) :
    ∃ g : Frame, settled g ∧ f.bag.Perm g.bag ∧ f.size = g.size ∧ f.value ≤ g.value := by
  exact FullTripletDP.settle f

theorem pair_scale (n : ℕ) :
    n * choose2 n = 3 * choose3 n + 2 * choose2 n ∧
    2 * choose2 n + n = n * n := by
  exact FullTripletDP.pair_scale n

theorem child_saving (d : ℕ) (u : Bud)
    (hl : 0 < u.1) (hr : u.1 ≤ d) (hu : u.2 ≤ best u.1) :
    u.2 ≤ d * choose2 u.1 ∧ (u.2 = d * choose2 u.1 → u = (1, 0)) := by
  exact FullTripletDP.child_saving d u hl hr hu

theorem reserve_identity (f : Frame) :
    f.value + f.w.1 * within f.arms + f.reserve =
      gains f.arms + f.w.2 + rim f.useD (mass f.x) (mass f.y) (mass f.z) f.w.1 := by
  exact FullTripletDP.reserve_identity f

theorem arm_bound (x : Arm) (d : ℕ)
    (h : ∀ u ∈ x, 0 < u.1 ∧ u.1 ≤ d ∧ u.2 ≤ best u.1) :
    gains x ≤ d * within x ∧ (gains x = d * within x → x = leaves (mass x)) := by
  exact FullTripletDP.arm_bound x d h

theorem d_swap (a b c d : ℕ) (ha : b ≤ a) (hd : d < b) :
    dLink a b c d ≤ link a d c b := by
  exact FullTripletDP.d_swap a b c d ha hd

theorem d_keep (a b c d : ℕ) (ha : b ≤ a) (hd : b ≤ d) :
    dLink a b c d ≤ link a b c d := by
  exact FullTripletDP.d_keep a b c d ha hd

theorem frame_upper (m : Bool) (a b c d : ℕ) (spread : 0 < a + b + c) (pos : 0 < d) :
    rim m a b c d + best d ≤ best (a + b + c + d) := by
  exact FullTripletDP.frame_upper m a b c d spread pos

theorem settled_bound (f : Frame) (hs : settled f) (hb : bounded f.size f.bag) :
    f.value ≤ best f.size ∧
    (best f.size ≤ f.value → f.arms = leaves (mass f.arms) ∧ f.w.2 = best f.w.1) := by
  exact FullTripletDP.settled_bound f hs hb

theorem block_bound (g : Block) (hb : bounded g.size g.children) :
    g.excess ≤ best g.size ∧
    (best g.size ≤ g.excess → g.margin = 0 ∧
      ∃ s d, 0 < s ∧ 0 < d ∧ s + d = g.size ∧
        g.children.Perm (leaves s ++ [(d, best d)])) := by
  exact FullTripletDP.block_bound g hb

theorem level_upper (n t : ℕ) (h : LevelTwo n t) : t ≤ best n := by
  exact FullTripletDP.level_upper n t h

theorem link_block (a b c d t : ℕ) :
    (Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)).size = a + b + c + d ∧
    (Block.la [] [] (leaves a) (leaves b) (leaves c) (d, t)).excess = link a b c d + t := by
  exact FullTripletDP.link_block a b c d t

theorem chain_realization (n t : ℕ) (h : Chain n t) : LevelTwo n t := by
  exact FullTripletDP.chain_realization n t h

theorem level_two_optimum (n : ℕ) (pos : 0 < n) :
    Chain n (best n) ∧ LevelTwo n (best n) ∧ ∀ t, LevelTwo n t → t ≤ best n := by
  exact FullTripletDP.level_two_optimum n pos

theorem optimizer_shape (g : Block) (ok : g.valid)
    (sub : ∀ u ∈ g.children, LevelTwo u.1 u.2)
    (high : ∀ t, LevelTwo g.size t → t ≤ g.excess) :
    g.margin = 0 ∧ ∃ s d, 0 < s ∧ 0 < d ∧ s + d = g.size ∧
      g.children.Perm (leaves s ++ [(d, best d)]) := by
  exact FullTripletDP.optimizer_shape g ok sub high

theorem ordered_count (n : ℕ) : Fintype.card (Fin 3 ↪ Fin n) = 6 * choose3 n := by
  exact FullTripletDP.ordered_count n

theorem relabel (n : ℕ) (f w : (Fin 3 ↪ Fin n) → ℝ)
    (total : ∑ j, f j = 2 * ((choose3 n : ℝ) + best n)) :
    ∃ σ : Equiv.Perm (Fin n),
      ((choose3 n : ℝ) + best n) * (∑ j, w j) ≤
        3 * choose3 n * (∑ j, w j * f (σ • j)) := by
  exact FullTripletDP.relabel n f w total

theorem worst_case (n : ℕ) (h : 3 ≤ n) :
    Chain n (best n) ∧
    (∀ f w : (Fin 3 ↪ Fin n) → ℝ, ∑ j, f j = 2 * ((choose3 n : ℝ) + best n) →
      ∃ σ : Equiv.Perm (Fin n), ((choose3 n : ℝ) + best n) * (∑ j, w j) ≤
        3 * choose3 n * (∑ j, w j * f (σ • j))) ∧
    ∀ t, LevelTwo n t → choose3 n + t ≤ choose3 n + best n := by
  exact FullTripletDP.worst_case n h

theorem picked (a q c : ℕ) (h : c ≤ q) :
    c * (choose2 a + a * (q - c)) ≤ intercept a q := by
  exact FullTripletDP.picked a q c h

theorem row_dominates (a b c d : ℕ) :
    link a b c d + best d ≤ row (a + b + c) d := by
  exact FullTripletDP.row_dominates a b c d

theorem row_attained (s d : ℕ) :
    ∃ a q, s = a + q ∧ row s d = link a (q - pick a q) (pick a q) d + best d := by
  exact FullTripletDP.row_attained s d

theorem row_optimum (n : ℕ) (h : 2 ≤ n) :
    (∀ s d, 0 < s → 0 < d → s + d = n → row s d ≤ best n) ∧
    ∃ s d, 0 < s ∧ 0 < d ∧ s + d = n ∧ row s d = best n := by
  exact FullTripletDP.row_optimum n h

theorem slope_order (s a b : ℕ) (h : a < b) (k : 2 * b ≤ s) :
    a * (s - a) < b * (s - b) := by
  exact FullTripletDP.slope_order s a b h k

theorem discard_middle (p q r u v w t : ℤ) (hp : p < q) (hq : q < r)
    (h : (u - v) * (r - q) ≥ (v - w) * (q - p)) :
    v + t * q ≤ max (u + t * p) (w + t * r) := by
  exact FullTripletDP.discard_middle p q r u v w t hp hq h

theorem discard_front (p q u v t t' : ℤ) (hp : p < q) (ht : t ≤ t')
    (h : u + t * p ≤ v + t * q) : u + t' * p ≤ v + t' * q := by
  exact FullTripletDP.discard_front p q u v t t' hp ht h

theorem delete_identity (a b c d : ℕ) :
    a * link (a - 1) b c d + b * link a (b - 1) c d +
      c * link a b (c - 1) d + d * link a b c (d - 1) + 3 * link a b c d =
      (a + b + c + d) * link a b c d := by
  exact FullTripletDP.delete_identity a b c d

theorem delete_bound (n : ℕ) :
    n * best n ≤ n * best (n - 1) + 3 * best n := by
  exact FullTripletDP.delete_bound n

theorem choose3_cubic (n : ℕ) :
    6 * (choose3 n : ℝ) = (n : ℝ)^3 - 3 * n^2 + 2 * n := by
  exact FullTripletDP.choose3_cubic n

theorem ratio_antitone : Antitone ratio := by
  exact FullTripletDP.ratio_antitone

theorem normalized (n : ℕ) :
    ratio n * (choose3 n : ℝ) = best n := by
  exact FullTripletDP.normalized n

theorem ratio_limit :
    Filter.Tendsto ratio Filter.atTop (nhds infExcess) ∧
    ∀ n, infExcess ≤ ratio n := by
  exact FullTripletDP.ratio_limit

theorem scaled_limit (m : ℕ) (h : 0 < m) :
    Filter.Tendsto (fun k : ℕ => 6 * (best (k * m) : ℝ) / (k : ℝ)^3)
      Filter.atTop (nhds (infExcess * (m : ℝ)^3)) := by
  exact FullTripletDP.scaled_limit m h

theorem cubic_link (a b c d : ℕ) :
    6 * link a b c d + 3 * (d * (a + b + c) + a * c) = cubic a b c d := by
  exact FullTripletDP.cubic_link a b c d

theorem variational_lower : ratioBound infExcess := by
  exact FullTripletDP.variational_lower

theorem variational_upper (r : ℝ) (h : ratioBound r) (n : ℕ) :
    6 * (best n : ℝ) ≤ r * (n : ℝ)^3 := by
  exact FullTripletDP.variational_upper r h n

theorem variational : IsLeast {r : ℝ | ratioBound r} infExcess := by
  exact FullTripletDP.variational

theorem fraction_lower (n : ℕ) :
    610426439486259105 / 1000000000000000000 < (1 + ratio n) / 3 := by
  exact FullTripletDP.fraction_lower n

theorem real_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    homogeneous a b c d ≤ infExcess * ((a + b + c + d)^3 - d^3) := by
  exact FullTripletDP.real_bound a b c d ha hb hc hd

theorem normalized_upper (r : ℝ) (h : ∀ p z t : ℝ, 0 ≤ p → p ≤ 1 →
    homogeneous p (1 - p - z) z t ≤ r * ((1 + t)^3 - t^3)) :
    infExcess ≤ r := by
  exact FullTripletDP.normalized_upper r h

theorem critical_exists : ∃ p, critical p := by
  exact FullTripletDP.critical_exists

theorem critical_bounds (p : ℝ) (hp : critical p) :
    831279318458777316 / 10^18 < alpha p ∧ alpha p < 831279318458777317 / 10^18 := by
  exact FullTripletDP.critical_bounds p hp

theorem critical_coarse (p : ℝ) (hp : critical p) :
    54 / 100 ≤ p ∧ p ≤ 55 / 100 ∧ 83 / 100 ≤ alpha p ∧ alpha p ≤ 84 / 100 := by
  exact FullTripletDP.critical_coarse p hp

theorem square_identity (r x z t : ℝ) :
    12 * r * (r * ((1 + t)^3 - t^3) - homogeneous x (1 - x - z) z t) =
      (6*r*t - (slope x - 3*r))^2 + gap r x + 9/2*r*x*(4*z - 2 + x)^2 := by
  exact FullTripletDP.square_identity r x z t

theorem gap_identity (p x : ℝ) (hp : critical p) :
    gap (alpha p) x = (x - p)^2 * quotient p (alpha p) x := by
  exact FullTripletDP.gap_identity p x hp

theorem quotient_pos (p x : ℝ) (hp : critical p) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 < quotient p (alpha p) x := by
  exact FullTripletDP.quotient_pos p x hp h₀ h₁

theorem tight_inequality (p x z t : ℝ) (hp : critical p) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    homogeneous x (1 - x - z) z t ≤ alpha p * ((1 + t)^3 - t^3) ∧
    (homogeneous x (1 - x - z) z t = alpha p * ((1 + t)^3 - t^3) ↔
      x = p ∧ z = (2-p)/4 ∧ t = (slope p - 3 * alpha p) / (6 * alpha p)) := by
  exact FullTripletDP.tight_inequality p x z t hp h₀ h₁

theorem elimination (p : ℝ) (hp : critical p) : sextic ((1 + alpha p) / 3) = 0 := by
  exact FullTripletDP.elimination p hp

theorem sextic_mono : StrictMonoOn sextic (Set.Icc (61 / 100) (62 / 100)) := by
  exact FullTripletDP.sextic_mono

theorem sharp_value (p : ℝ) (hp : critical p) : infExcess = alpha p := by
  exact FullTripletDP.sharp_value p hp

theorem exact_limit :
    let τ := (1 + infExcess) / 3
    610426439486259105 / 10^18 < τ ∧ τ < 610426439486259106 / 10^18 ∧
    sextic τ = 0 ∧
    (∀ z ∈ Set.Icc (61/100 : ℝ) (62/100), sextic z = 0 → z = τ) ∧
    Filter.Tendsto (fun n => (1 + ratio n) / 3) Filter.atTop (nhds τ) ∧
    ∀ n, τ ≤ (1 + ratio n) / 3 := by
  exact FullTripletDP.exact_limit

theorem compositions_exact (n : ℕ) (xs : List ℕ) :
    xs ∈ compositions n ↔ ValidComposition n xs := by
  exact FullTripletDP.compositions_exact n xs

theorem side_dp_upper (E : ℕ → ℕ) (B n : ℕ) (xs : List ℕ)
    (valid : ValidComposition n xs) : sideScore E B xs ≤ sideDP E B n := by
  exact FullTripletDP.side_dp_upper E B n xs valid

theorem side_dp_attains (E : ℕ → ℕ) (B n : ℕ) :
    ∃ xs, ValidComposition n xs ∧ sideDP E B n = sideScore E B xs := by
  exact FullTripletDP.side_dp_attains E B n

theorem side_dp_zero (E : ℕ → ℕ) (B : ℕ) : sideDP E B 0 = 0 := by
  exact FullTripletDP.side_dp_zero E B

theorem side_dp_recurrence (E : ℕ → ℕ) (B n : ℕ) :
    sideDP E B (n + 1) = (Finset.range (n + 1)).sup
      (fun k => E (k + 1) + sideDP E B (n - k) + B * (k + 1) * (n - k)) := by
  exact FullTripletDP.side_dp_recurrence E B n

theorem independent_sides (d : ℕ) (E : ℕ → ℕ) (S B : Fin d → ℕ) (K : ℕ) :
    (∀ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) →
      K + ∑ i, sideScore E (B i) (xs i) ≤ K + ∑ i, sideDP E (B i) (S i)) ∧
    ∃ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) ∧
      K + ∑ i, sideScore E (B i) (xs i) = K + ∑ i, sideDP E (B i) (S i) := by
  exact FullTripletDP.independent_sides d E S B K

theorem side_order_invariant (E : ℕ → ℕ) (B : ℕ) (xs ys : List ℕ)
    (perm : xs.Perm ys) : sideScore E B xs = sideScore E B ys := by
  exact FullTripletDP.side_order_invariant E B xs ys perm

theorem optimum_bellman (F : RecipeFamily) (n : ℕ) :
    optimum F n = bellman F (optimum F) n := by
  exact FullTripletDP.optimum_bellman F n

theorem representation_optimum (F : RecipeFamily) (n : ℕ) :
    Derives F n (optimum F n) ∧ ∀ g, Derives F n g → g ≤ optimum F n := by
  exact FullTripletDP.representation_optimum F n

theorem side_children_smaller (n S : ℕ) (xs : List ℕ)
    (valid : ValidComposition S xs) (small : S < n) :
    ∀ a ∈ xs, 0 < a ∧ a < n := by
  exact FullTripletDP.side_children_smaller n S xs valid small

theorem side_coefficient_bound (d n : ℕ) (S δ : Fin d → ℕ)
    (total : (∑ i, S i) ≤ n) (bounds : ∀ i, δ i ≤ 2) :
    (∑ i, δ i * S i) ≤ 2 * n := by
  exact FullTripletDP.side_coefficient_bound d n S δ total bounds

theorem generator_side_bound (m k s e : ℕ)
    (sinks : s ≤ k)
    (balance : 2 + 2 * m + (k - s) = m + 2 * k)
    (edges : e = 2 + 2 * m + (k - s)) :
    e + s + 2 ≤ 5 * k := by
  exact FullTripletDP.generator_side_bound m k s e sinks balance edges

theorem vector_count_bound (d N : ℕ) :
    (boundedVectors d N).card ≤ (N + 1) ^ d := by
  exact FullTripletDP.vector_count_bound d N

theorem side_transition_bound (N : ℕ) :
    (sideTransitions N).card ≤ (N + 1) ^ 2 * (2 * N + 1) := by
  exact FullTripletDP.side_transition_bound N

end FullTripletDPChallenge
