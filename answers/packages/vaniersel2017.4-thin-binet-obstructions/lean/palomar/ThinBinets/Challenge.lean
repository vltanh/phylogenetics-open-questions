module

public import ThinBinets.ChainData
public import ThinBinets.LiftData
public import ThinBinets.SparseData

set_option autoImplicit false

@[expose] public section

namespace ThinBinetsChallenge
open ThinBinets Filter Topology Finset Function Equiv
open scoped Classical

theorem plan_pull {X Y : Type} (t : Plan X) (f : Y → X) (x y : Y) :
    (t.pull f).call x y = t.call (f x) (f y) := by
  sorry

theorem expr_plan {n : ℕ} (t : Expr n) (x y : Fin n) : t.plan.call x y = t.colour x y := by
  sorry

theorem plan_expr {n : ℕ} (t : Plan (Fin n)) (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ e : Expr n, e.labels = S ∧ e.leafCount = S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, e.colour x y = t.call x y := by
  sorry

theorem orders {X : Type} [Fintype X]
    (t : Plan X) : ∃ f g : X → ℕ, Represents t f g := by
  sorry

theorem one_collision {X : Type} [Fintype X]
    {f : X → ℕ} (hf : Injective f) (k : ℕ) (x : X) :
    ∑ y, collision k f x y ≤ (Fintype.card X / k : ℕ) := by
  sorry

theorem total_collision {X : Type} [Fintype X] {k : ℕ}
    {f : X → ℕ} (hf : Injective f) (hk : 0 < k) :
    ∑ x, ∑ y, collision k f x y ≤ loss X k := by
  sorry

theorem grid_approx {X : Type} [Fintype X] {k : ℕ}
    [Nonempty X] {w : Reward X} (hw : Bounded w) (hk : 0 < k) (t : Plan X) :
    ∃ p : Plan (Board k), ∃ a : X → Board k, score w t ≤ score w (p.pull a) + 2 * loss X k := by
  sorry

theorem moment_identity {ι : Type} [Fintype ι] (a : ℝ) (y : Word ι) :
    (∑ x : Word ι, a ^ agreement x y) = (a + 2) ^ Fintype.card ι := by
  sorry

theorem bad_count_bound {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    ((Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))).card : ℝ) *
      a ^ k ≤ (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
  sorry

theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  sorry

theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  sorry

theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  sorry

theorem expression_is_encoded {n : ℕ} (t : Expr n) (ht : t.leafCount = n) :
    ∃ c : Code n, decodeProfile c = t.profile := by
  sorry

theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  sorry

theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  sorry

theorem momentGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < momentGap ε := by
  sorry

theorem prefix_entropy_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
        δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  sorry

theorem pair_card_cast (n : ℕ) :
    (Fintype.card (Pair n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  sorry

theorem power_certificate_of_entropy (n N k : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hk : ((1 / 3 : ℝ) + ε) * (N : ℝ) ≤ k)
    (he : (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
      (N : ℝ) * momentGap ε) :
    (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) * (3 + ε) ^ N <
      3 ^ N * (1 + ε) ^ k := by
  sorry

theorem binet_certificate_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
          (3 + ε) ^ Fintype.card (Pair n) <
        3 ^ Fintype.card (Pair n) *
          (1 + ε) ^ ⌈((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ)⌉₊ := by
  sorry

theorem asymptotic_third_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Word (Pair n),
      ∀ t : Expr n, t.leafCount = n →
        (agreement x t.profile : ℝ) <
          ((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ) := by
  sorry

theorem sign_moments {X : Type} [Fintype X]
    (d : X → ℝ) (S : Finset X) :
    (∑ σ, signedTotal d S σ ^ 2) = FieldSize (X → Bool) * ∑ i ∈ S, d i ^ 2 ∧
    (∑ σ, signedTotal d S σ ^ 4) ≤ 3 * FieldSize (X → Bool) * (∑ i ∈ S, d i ^ 2)^2 := by
  sorry

theorem absolute_signs {X : Type} [Fintype X]
    (d : X → ℝ) (h : ∀ i, (d i)^2 ≤ 1)
    {r : ℝ} (p : 0 < r) (n : FieldSize X ≤ r^2) :
    FieldSize (X → Bool) * (∑ i, d i^2) ≤ 2 * r * ∑ σ, |signedTotal d univ σ| := by
  sorry

theorem large_cut {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    singles D * FieldSize (X → Bool) ≤ 8 * r * ∑ σ, benefit D σ := by
  sorry

theorem expose_bits {X : Type} [Fintype X]
    (f : (X → Bool) → ℝ) :
    ∃ a, Exposure f univ a ∧ (∑ σ, f σ) ≤ FieldSize (X → Bool) * f a := by
  sorry

theorem sweep_gain {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (a : X → Bool)
    {f g : X → ℕ} (hf : Injective f) (op : ∀ x y, g x < g y ↔ f y < f x) :
    2 * sweep D (tier D a) f g 0 + sweep D (tier D a) f g 1 + sweep D (tier D a) f g 2 =
    4 * totalWeight D + 2 * benefit D a := by
  sorry

theorem order_gain {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    ∃ a : X → Bool, Exposure (benefit D) univ a ∧
      ∃ f : X → ℕ, Injective f ∧ Rotated D a f ∧
      16 * r * totalWeight D + singles D ≤ 32 * r * forward D f := by
  sorry

theorem realize_order {X : Type} [Fintype X]
    (T D : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℕ) :
    forward D f ≤ objective T D (series (Rank f) (Fintype.card X)) := by
  sorry

theorem upper_opt {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (t : Plan X) :
    4 * objective T D t ≤ 4 * totalWeight T + 2 * totalWeight D + singles D := by
  sorry

theorem sparse_ratio {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∀ t : Plan X, (8*r+1) * objective T D t ≤ (24*r+1) *
        max (objective T D .tips) (objective T D (series (Rank f) (Fintype.card X))) := by
  sorry

theorem input_bound {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∃ t ∈ ({Plan.tips,series (Rank f) (Fintype.card X)} : Finset (Plan X)),
        totalWeight T + totalWeight D ≤ 3 * objective T D t ∧
        ((∀ x y, D x y = 0 ∨ D y x = 0) →
          (8*r+1) * (totalWeight T + totalWeight D) ≤ (24*r+1) * objective T D t) := by
  sorry

theorem word_lower {n : ℕ} (hn : 0 < n) (w : Word (Pair n)) :
    ∃ t : Plan (Fin n), (8 * Real.sqrt n + 1) * FieldSize (Pair n) ≤
      (24 * Real.sqrt n + 1) * (agreement w (planWord t) : ℝ) := by
  sorry

theorem jump_moment {ι : Type} [Fintype ι]
    (a b : Word ι) (r : ℝ) :
    ∑ w, Real.exp (r * deltaScore a b w) ≤
      FieldSize (Word ι) * Real.exp (r^2 / 2 * separation a b) := by
  sorry

theorem selected_jump {ι : Type} [Fintype ι]
    {C : Type} [Fintype C]
    (c : Word ι → C) (a b : Word ι → Word ι)
    (e : ∀ u v, c u = c v → a u = a v ∧ b u = b v)
    {r t h : ℝ} (p : 0 < r) (rad : ∀ u, separation (a u) (b u) ≤ h)
    (sz : FieldSize C * Real.exp (r^2 / 2 * h) ≤ Real.exp (r*t)) :
    (∑ w, deltaScore (a w) (b w) w) ≤ FieldSize (Word ι) * t := by
  sorry

theorem adjacent {n k : ℕ} {t : Plan (Fin n)} {f g : Fin n → ℕ}
    (h : Represents t f g) (hk : 0 < k) :
    separation (rankWord (k*4) f g) (rankWord k f g) ≤ 4 * (n:ℝ)^2 / k := by
  sorry

theorem mean_increment {n : ℕ} (hn : 0 < n) (i : ℕ)
    {t : Word (Pair n) → Plan (Fin n)} {f g : Word (Pair n) → Fin n → ℕ}
    (h : ∀ w, Represents (t w) (f w) (g w)) :
    (∑ w, deltaScore (rankWord (4^i*4) (f w) (g w)) (rankWord (4^i) (f w) (g w)) w) ≤
    FieldSize (Word (Pair n)) * ((4*(i:ℝ)+6)*n*Real.sqrt n/2^i) := by
  sorry

theorem third_rate {n : ℕ} (hn : 0 < n) :
    ∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ FieldSize (Pair n) / 3 + 20*n*Real.sqrt n := by
  sorry

theorem finite_window {n : ℕ} (h : 2 ≤ n) :
    (∀ w : Word (Pair n), ∃ t : Plan (Fin n),
      (1/3 + 2/(75 * Real.sqrt n)) * FieldSize (Pair n) ≤ (agreement w (planWord t) : ℝ)) ∧
    (∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ (1/3 + 80/Real.sqrt n) * FieldSize (Pair n)) := by
  sorry

theorem orthogonal {F : Type} [Field F] [Fintype F]
    {i j : F} (h : i ≠ j) (f g : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ u : F × F, f (line u i) * g (line u j)) = 0 := by
  sorry

theorem variance_bound {F : Type} [Field F] [Fintype F]
    (I : Finset F) (f : F → F → ℝ) (b : ℝ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b) :
    (∑ u : F × F, (∑ i ∈ I, f i (line u i))^2) ≤
      FieldSize (F × F) * I.card * b^2 := by
  sorry

theorem absolute_bound {F : Type} [Field F] [Fintype F]
    (I : Finset F) (f : F → F → ℝ) (b δ : ℝ) (pd : 0 < δ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b)
    (big : b^2 ≤ I.card * δ^2) :
    (∑ u : F × F, |∑ i ∈ I, f i (line u i)|) ≤
      FieldSize (F × F) * (I.card * δ) := by
  sorry

theorem joint_sample {F : Type} [Field F] [Fintype F]
    {A : Type} [Fintype A] {I : Finset F} {δ : ℝ} (pd : 0 < δ)
    (big : 4 ≤ I.card * δ^2) (g : A → F → ℝ) (h : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 2) :
    ∃ u : F × F, (∑ a, deviation I u (g a)) ≤ FieldSize A * (FieldSize F * δ) := by
  sorry

theorem greedy_exists {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]
    (w : Reward F) (p : Plan C) (idx : F → ℕ) (I : Finset F)
    (u : F × F) (guess : F → C) : ∃ a, Greedy w p idx I u guess a := by
  sorry

theorem telescope {F C : Type} [Fintype F]
    (w : Reward F) (p : Plan C) {idx : F → ℕ} (inj : Injective idx)
    (a b : F → C) :
    let localPay := fun x c => before w p idx a x c + ∑ y, after w p idx b x c y
    score w (p.pull b) - score w (p.pull a) = ∑ x, (localPay x (b x) - localPay x (a x)) := by
  sorry

theorem template_bound {F C : Type} [Field F] [Fintype F] [Fintype C]
    {w : Reward F} (hw : Bounded w) {idx : F → ℕ} (inj : Injective idx)
    {I : Finset F} {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w C idx I t)
    (p : Plan C) (b : F → C) :
    score w (p.pull b) ≤ score w t + 2 * FieldSize C * FieldSize F ^ 2 * δ := by
  sorry

theorem dense_bound {F : Type} [Field F] [Fintype F]
    {k : ℕ} (hk : 0 < k) {w : Reward F} (hw : Bounded w)
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} {δ : ℝ}
    (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w (Board k) idx I t) (r : Plan F) :
    score w r ≤ score w t + (2 / (k:ℝ) + 2 * (k:ℝ)^2 * δ) * FieldSize F ^ 2 := by
  sorry

theorem trial_count {F : Type} [Fintype F]
    (C : Type) [Fintype C] (I : Finset F) :
    Fintype.card (Trial F C I) ≤
      3 ^ (Fintype.card C ^ 2) * (Fintype.card F ^ 2 * Fintype.card C ^ I.card) := by
  sorry

theorem search_exists {F : Type} [Field F] [Fintype F]
    (w : Reward F) (C : Type) [Fintype C] [Nonempty C]
    (idx : F → ℕ) (I : Finset F) :
    ∃ run : Trial F C I → Plan F, Tested w C idx I run ∧
      ∃ i, (∀ j, score w (run j) ≤ score w (run i)) ∧ Wins w C idx I (run i) := by
  sorry

theorem dense_ratio {F : Type} [Field F] [Fintype F]
    {T D : F → F → ℝ} (hT : ∀ x y, 0 ≤ T x y ∧ T x y ≤ 1)
    (hD : SimpleDigraph D) {k : ℕ} (hk : 0 < k) {ε ρ : ℝ} (pe : 0 < ε)
    (fine : 192 ≤ ε * ρ * k)
    (dense : ρ * FieldSize F ^ 2 ≤ 16 * (totalWeight T + totalWeight D))
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} (long : 4*(k:ℝ)^6 ≤ I.card)
    {t : Plan F} (win : Wins (table T D) (Board k) idx I t) (s : Plan F) :
    (1-ε) * objective T D s ≤ objective T D t := by
  sorry

theorem cousin_test {X : Type} (t : Tree3 X) (x y z : X) (h : t.cousin x y z) :
    query t.triangle.call x y z = 1 := by
  sorry

theorem completeness {X M J : Type} [Fintype M] [Fintype J]
    (B : Batch M X J) (p : Probe M) (k : ℕ) (f : X → ℕ) (t : Tree3 X) :
    2 * B.payoff p k f t - 1 ≤ B.value p t.triangle := by
  sorry

theorem iid_third (k : ℕ) (d : Law (Board k)) : iid d (query classify) = 1 / 3 := by
  sorry

theorem probe_bound {M X : Type} [Fintype M] {k : ℕ}
    {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    {t : Plan X} {f g : X → ℕ} (h : Represents t f g) {a : M → X} (hi : Injective a) :
    p.test a t ≤ 1 / 3 + 1 / (k:ℝ) + p.ties k (f ∘ a) + p.ties k (g ∘ a) := by
  sorry

theorem soundness {M X J : Type} [Fintype M] {k : ℕ} [Fintype J]
    [Fintype X] {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    (B : Batch M X J)
    (no : ∀ f : X → ℕ, Injective f → ∃ t, B.payoff p k f t ≤ 3 / (k:ℝ))
    (t : Plan X) : B.value p t ≤ 1/3 + 13/(k:ℝ) := by
  sorry

theorem random_pair {M : Type} [Fintype M]
    {k : ℕ} (hk : 0 < k) (hm : 2 ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) {x y : M} (ne : x ≠ y) :
    (∑ π : Perm M, collision k (f ∘ π) x y) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  sorry

theorem random_order {M : Type} [Fintype M]
    {k : ℕ} (p : Probe M) (hk : 0 < k)
    (hm : 2 ≤ Fintype.card M) (l : k ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) (a : Perm M → ℝ)
    (u : ∀ π, a π ≤ p.envelope k (f ∘ π)) :
    (∑ π, a π) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  sorry

theorem compile_tests {X I : Type} [Fintype I]
    {M : Type} [Fintype M] [Fintype X]
    {r : X → ℕ} (h : Injective r) (B : Batch M X I) (p : Probe M) :
    Triangular r (compiled r B p) ∧ ∀ t : Plan X, score (compiled r B p) t = B.value p t := by
  sorry

theorem palette (F : Type) [Fintype F] [Nonempty F] (w : Fin 3 → ℝ)
    (h : ∀ c, 0 ≤ w c) (b : ∑ c, w c ≤ 1) :
    ∃ m : F → Option (Fin 3), rounded w m := by
  sorry

theorem sparse_blow {X : Type} {F : Type} [Field F] [Fintype F] {w : Reward X} {r : X → ℕ}
    (h : Triangular r w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y)) :
    SparseSet (blow m) := by
  sorry

theorem rectangle {F : Type} [Field F] [Fintype F]
    {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Fin 3 → ℝ} {m : F → Option (Fin 3)} (h : rounded w m)
    (c : Fin 3) (A B : Cloud F → Bool) :
    |∑ u, ∑ v, if A u && B v then bit m c (crossKey u v) - w c else 0| ≤
      FieldSize (Cloud F)^2 * errorRate δ F := by
  sorry

theorem distortion {X : Type} [Fintype X] {k : ℕ} {F : Type} [Field F] [Fintype F]
    {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Reward X} (b : Bounded w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y))
    (hk : 0 < k) (t : Plan (X × Cloud F)) :
    |score (blow m) t - score (liftWeight (Cloud F) w) t| ≤
      FieldSize (Cloud F)^2 * price k δ X F := by
  sorry

theorem lift_plan {X : Type} [Fintype X]
    (Y : Type) [Fintype Y] (w : Reward X) (t : Plan X) :
    score (liftWeight Y w) (t.pull Prod.fst) = FieldSize Y ^ 2 * score w t := by
  sorry

theorem project_plan {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty Y] {w : Reward X} (z : ∀ x c, w x x c = 0)
    (t : Plan (X × Y)) :
    ∃ a : Plan X, score (liftWeight Y w) t ≤ FieldSize Y ^ 2 * score w a := by
  sorry

theorem thin_gap {X F : Type} [Fintype X] [Field F] [Fintype F] {K k : ℕ}
    {M J : Type} [Fintype M] [Fintype J]
    {p : Probe M} (mix : p.Mixes k) (B : Batch M X J) {r : X → ℕ} (hr : Injective r)
    (hk : 0 < k) (hK : 0 < K) (h : 6*(k:ℝ)*(FieldSize X)^2 ≤ K)
    (sz : 4*(K:ℝ)^10 ≤ FieldSize F) :
    (∃ m : Paint X F, ∀ x y, rounded (compiled r B p x y) (m x y)) ∧
    ∀ m : Paint X F, (∀ x y, rounded (compiled r B p x y) (m x y)) →
    SparseSet (blow m) ∧
    ((∃ f t, 1 - 1/(k:ℝ) ≤ B.payoff p k f t) →
        ∃ s, FieldSize (Cloud F)^2 * (1 - 3/(k:ℝ)) ≤ score (blow m) s) ∧
    ((∀ f : X → ℕ, Injective f → ∃ t, B.payoff p k f t ≤ 3/(k:ℝ)) →
        ∀ s, score (blow m) s ≤ FieldSize (Cloud F)^2 * (1/3 + 14/(k:ℝ))) := by
  sorry

end ThinBinetsChallenge
