module

public import ThinBinets

set_option autoImplicit false

@[expose] public section

namespace ThinBinetsChallenge
open ThinBinets Filter Topology Finset Function Equiv
open scoped Classical

theorem plan_pull {X Y : Type} (t : Plan X) (f : Y → X) (x y : Y) :
    (t.pull f).call x y = t.call (f x) (f y) := by
  exact ThinBinets.plan_pull t f x y

theorem expr_plan {n : ℕ} (t : Expr n) (x y : Fin n) : t.plan.call x y = t.colour x y := by
  exact ThinBinets.expr_plan t x y

theorem plan_expr {n : ℕ} (t : Plan (Fin n)) (S : Finset (Fin n)) (h : S.Nonempty) :
    ∃ e : Expr n, e.labels = S ∧ e.leafCount = S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, e.colour x y = t.call x y := by
  exact ThinBinets.plan_expr t S h

theorem orders {X : Type} [Fintype X]
    (t : Plan X) : ∃ f g : X → ℕ, Represents t f g := by
  exact ThinBinets.orders t

theorem one_collision {X : Type} [Fintype X]
    {f : X → ℕ} (hf : Injective f) (k : ℕ) (x : X) :
    ∑ y, collision k f x y ≤ (Fintype.card X / k : ℕ) := by
  exact ThinBinets.one_collision hf k x

theorem total_collision {X : Type} [Fintype X] {k : ℕ}
    {f : X → ℕ} (hf : Injective f) (hk : 0 < k) :
    ∑ x, ∑ y, collision k f x y ≤ loss X k := by
  exact ThinBinets.total_collision hf hk

theorem grid_approx {X : Type} [Fintype X] {k : ℕ}
    [Nonempty X] {w : Reward X} (hw : Bounded w) (hk : 0 < k) (t : Plan X) :
    ∃ p : Plan (Board k), ∃ a : X → Board k, score w t ≤ score w (p.pull a) + 2 * loss X k := by
  exact ThinBinets.grid_approx hw hk t

theorem moment_identity {ι : Type} [Fintype ι] (a : ℝ) (y : Word ι) :
    (∑ x : Word ι, a ^ agreement x y) = (a + 2) ^ Fintype.card ι := by
  exact ThinBinets.moment_identity a y

theorem bad_count_bound {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    ((Finset.univ.filter (fun x : Word ι => ∃ c, k ≤ agreement x (f c))).card : ℝ) *
      a ^ k ≤ (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι := by
  exact ThinBinets.bad_count_bound f a ha k

theorem finite_obstruction {ι C : Type} [Fintype ι] [Fintype C]
    (f : C → Word ι) (a : ℝ) (ha : 1 ≤ a) (k : ℕ)
    (h : (Fintype.card C : ℝ) * (a + 2) ^ Fintype.card ι <
      3 ^ Fintype.card ι * a ^ k) :
    ∃ x : Word ι, ∀ c, agreement x (f c) < k := by
  exact ThinBinets.finite_obstruction f a ha k h

theorem read_encode {n : ℕ} (t : Expr n) (rest : List (Token n)) :
    readStack (t.encode ++ rest) = t :: readStack rest := by
  exact ThinBinets.read_encode t rest

theorem encode_length {n : ℕ} (t : Expr n) :
    t.encode.length + 1 = 2 * t.leafCount := by
  exact ThinBinets.encode_length t

theorem expression_is_encoded {n : ℕ} (t : Expr n) (ht : t.leafCount = n) :
    ∃ c : Code n, decodeProfile c = t.profile := by
  exact ThinBinets.expression_is_encoded t ht

theorem code_card (n : ℕ) :
    Fintype.card (Code n) = (n + 2) ^ (2 * n - 1) := by
  exact ThinBinets.code_card n

theorem binet_obstruction (n k : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h : (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
      (a + 2) ^ Fintype.card (Pair n) <
      3 ^ Fintype.card (Pair n) * a ^ k) :
    ∃ x : Word (Pair n), ∀ t : Expr n, t.leafCount = n →
      agreement x t.profile < k := by
  exact ThinBinets.binet_obstruction n k a ha h

theorem momentGap_pos {ε : ℝ} (hε : 0 < ε) : 0 < momentGap ε := by
  exact ThinBinets.momentGap_pos hε

theorem prefix_entropy_eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
        δ * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  exact ThinBinets.prefix_entropy_eventually_lt hδ

theorem pair_card_cast (n : ℕ) :
    (Fintype.card (Pair n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  exact ThinBinets.pair_card_cast n

theorem power_certificate_of_entropy (n N k : ℕ) (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hk : ((1 / 3 : ℝ) + ε) * (N : ℝ) ≤ k)
    (he : (2 * (n : ℝ) - 1) * Real.log ((n : ℝ) + 2) <
      (N : ℝ) * momentGap ε) :
    (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) * (3 + ε) ^ N <
      3 ^ N * (1 + ε) ^ k := by
  exact ThinBinets.power_certificate_of_entropy n N k hn hε hk he

theorem binet_certificate_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((n + 2) ^ (2 * n - 1) : ℕ) : ℝ) *
          (3 + ε) ^ Fintype.card (Pair n) <
        3 ^ Fintype.card (Pair n) *
          (1 + ε) ^ ⌈((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ)⌉₊ := by
  exact ThinBinets.binet_certificate_eventually hε

theorem asymptotic_third_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Word (Pair n),
      ∀ t : Expr n, t.leafCount = n →
        (agreement x t.profile : ℝ) <
          ((1 / 3 : ℝ) + ε) * (Fintype.card (Pair n) : ℝ) := by
  exact ThinBinets.asymptotic_third_obstruction hε

theorem sign_moments {X : Type} [Fintype X]
    (d : X → ℝ) (S : Finset X) :
    (∑ σ, signedTotal d S σ ^ 2) = FieldSize (X → Bool) * ∑ i ∈ S, d i ^ 2 ∧
    (∑ σ, signedTotal d S σ ^ 4) ≤ 3 * FieldSize (X → Bool) * (∑ i ∈ S, d i ^ 2)^2 := by
  exact ThinBinets.sign_moments d S

theorem absolute_signs {X : Type} [Fintype X]
    (d : X → ℝ) (h : ∀ i, (d i)^2 ≤ 1)
    {r : ℝ} (p : 0 < r) (n : FieldSize X ≤ r^2) :
    FieldSize (X → Bool) * (∑ i, d i^2) ≤ 2 * r * ∑ σ, |signedTotal d univ σ| := by
  exact ThinBinets.absolute_signs d h p n

theorem large_cut {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    singles D * FieldSize (X → Bool) ≤ 8 * r * ∑ σ, benefit D σ := by
  exact ThinBinets.large_cut h p n

theorem expose_bits {X : Type} [Fintype X]
    (f : (X → Bool) → ℝ) :
    ∃ a, Exposure f univ a ∧ (∑ σ, f σ) ≤ FieldSize (X → Bool) * f a := by
  exact ThinBinets.expose_bits f

theorem sweep_gain {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (a : X → Bool)
    {f g : X → ℕ} (hf : Injective f) (op : ∀ x y, g x < g y ↔ f y < f x) :
    2 * sweep D (tier D a) f g 0 + sweep D (tier D a) f g 1 + sweep D (tier D a) f g 2 =
    4 * totalWeight D + 2 * benefit D a := by
  exact ThinBinets.sweep_gain h a hf op

theorem order_gain {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) {r : ℝ}
    (p : 0 < r) (n : FieldSize X ≤ r^2) :
    ∃ a : X → Bool, Exposure (benefit D) univ a ∧
      ∃ f : X → ℕ, Injective f ∧ Rotated D a f ∧
      16 * r * totalWeight D + singles D ≤ 32 * r * forward D f := by
  exact ThinBinets.order_gain h p n

theorem realize_order {X : Type} [Fintype X]
    (T D : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (f : X → ℕ) :
    forward D f ≤ objective T D (series (Rank f) (Fintype.card X)) := by
  exact ThinBinets.realize_order T D hT f

theorem upper_opt {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (t : Plan X) :
    4 * objective T D t ≤ 4 * totalWeight T + 2 * totalWeight D + singles D := by
  exact ThinBinets.upper_opt h T hT t

theorem sparse_ratio {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∀ t : Plan X, (8*r+1) * objective T D t ≤ (24*r+1) *
        max (objective T D .tips) (objective T D (series (Rank f) (Fintype.card X))) := by
  exact ThinBinets.sparse_ratio h T hT p n

theorem input_bound {X : Type} [Fintype X]
    {D : X → X → ℝ} (h : SimpleDigraph D) (T : X → X → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) {r : ℝ} (p : 1 ≤ r) (n : FieldSize X ≤ r^2) :
    ∃ f : X → ℕ, Injective f ∧ (∃ a, Exposure (benefit D) univ a ∧ Rotated D a f) ∧
      ∃ t ∈ ({Plan.tips,series (Rank f) (Fintype.card X)} : Finset (Plan X)),
        totalWeight T + totalWeight D ≤ 3 * objective T D t ∧
        ((∀ x y, D x y = 0 ∨ D y x = 0) →
          (8*r+1) * (totalWeight T + totalWeight D) ≤ (24*r+1) * objective T D t) := by
  exact ThinBinets.input_bound h T hT p n

theorem word_lower {n : ℕ} (hn : 0 < n) (w : Word (Pair n)) :
    ∃ t : Plan (Fin n), (8 * Real.sqrt n + 1) * FieldSize (Pair n) ≤
      (24 * Real.sqrt n + 1) * (agreement w (planWord t) : ℝ) := by
  exact ThinBinets.word_lower hn w

theorem jump_moment {ι : Type} [Fintype ι]
    (a b : Word ι) (r : ℝ) :
    ∑ w, Real.exp (r * deltaScore a b w) ≤
      FieldSize (Word ι) * Real.exp (r^2 / 2 * separation a b) := by
  exact ThinBinets.jump_moment a b r

theorem selected_jump {ι : Type} [Fintype ι]
    {C : Type} [Fintype C]
    (c : Word ι → C) (a b : Word ι → Word ι)
    (e : ∀ u v, c u = c v → a u = a v ∧ b u = b v)
    {r t h : ℝ} (p : 0 < r) (rad : ∀ u, separation (a u) (b u) ≤ h)
    (sz : FieldSize C * Real.exp (r^2 / 2 * h) ≤ Real.exp (r*t)) :
    (∑ w, deltaScore (a w) (b w) w) ≤ FieldSize (Word ι) * t := by
  exact ThinBinets.selected_jump c a b e p rad sz

theorem adjacent {n k : ℕ} {t : Plan (Fin n)} {f g : Fin n → ℕ}
    (h : Represents t f g) (hk : 0 < k) :
    separation (rankWord (k*4) f g) (rankWord k f g) ≤ 4 * (n:ℝ)^2 / k := by
  exact ThinBinets.adjacent h hk

theorem mean_increment {n : ℕ} (hn : 0 < n) (i : ℕ)
    {t : Word (Pair n) → Plan (Fin n)} {f g : Word (Pair n) → Fin n → ℕ}
    (h : ∀ w, Represents (t w) (f w) (g w)) :
    (∑ w, deltaScore (rankWord (4^i*4) (f w) (g w)) (rankWord (4^i) (f w) (g w)) w) ≤
    FieldSize (Word (Pair n)) * ((4*(i:ℝ)+6)*n*Real.sqrt n/2^i) := by
  exact ThinBinets.mean_increment hn i h

theorem third_rate {n : ℕ} (hn : 0 < n) :
    ∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ FieldSize (Pair n) / 3 + 20*n*Real.sqrt n := by
  exact ThinBinets.third_rate hn

theorem finite_window {n : ℕ} (h : 2 ≤ n) :
    (∀ w : Word (Pair n), ∃ t : Plan (Fin n),
      (1/3 + 2/(75 * Real.sqrt n)) * FieldSize (Pair n) ≤ (agreement w (planWord t) : ℝ)) ∧
    (∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ (1/3 + 80/Real.sqrt n) * FieldSize (Pair n)) := by
  exact ThinBinets.finite_window h

theorem orthogonal {F : Type} [Field F] [Fintype F]
    {i j : F} (h : i ≠ j) (f g : F → ℝ) (hf : ∑ x, f x = 0) :
    (∑ u : F × F, f (line u i) * g (line u j)) = 0 := by
  exact ThinBinets.orthogonal h f g hf

theorem variance_bound {F : Type} [Field F] [Fintype F]
    (I : Finset F) (f : F → F → ℝ) (b : ℝ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b) :
    (∑ u : F × F, (∑ i ∈ I, f i (line u i))^2) ≤
      FieldSize (F × F) * I.card * b^2 := by
  exact ThinBinets.variance_bound I f b h hb

theorem absolute_bound {F : Type} [Field F] [Fintype F]
    (I : Finset F) (f : F → F → ℝ) (b δ : ℝ) (pd : 0 < δ)
    (h : ∀ i, ∑ x, f i x = 0) (hb : ∀ i x, |f i x| ≤ b)
    (big : b^2 ≤ I.card * δ^2) :
    (∑ u : F × F, |∑ i ∈ I, f i (line u i)|) ≤
      FieldSize (F × F) * (I.card * δ) := by
  exact ThinBinets.absolute_bound I f b δ pd h hb big

theorem joint_sample {F : Type} [Field F] [Fintype F]
    {A : Type} [Fintype A] {I : Finset F} {δ : ℝ} (pd : 0 < δ)
    (big : 4 ≤ I.card * δ^2) (g : A → F → ℝ) (h : ∀ a x, 0 ≤ g a x ∧ g a x ≤ 2) :
    ∃ u : F × F, (∑ a, deviation I u (g a)) ≤ FieldSize A * (FieldSize F * δ) := by
  exact ThinBinets.joint_sample pd big g h

theorem greedy_exists {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]
    (w : Reward F) (p : Plan C) (idx : F → ℕ) (I : Finset F)
    (u : F × F) (guess : F → C) : ∃ a, Greedy w p idx I u guess a := by
  exact ThinBinets.greedy_exists w p idx I u guess

theorem telescope {F C : Type} [Fintype F]
    (w : Reward F) (p : Plan C) {idx : F → ℕ} (inj : Injective idx)
    (a b : F → C) :
    let localPay := fun x c => before w p idx a x c + ∑ y, after w p idx b x c y
    score w (p.pull b) - score w (p.pull a) = ∑ x, (localPay x (b x) - localPay x (a x)) := by
  exact ThinBinets.telescope w p inj a b

theorem template_bound {F C : Type} [Field F] [Fintype F] [Fintype C]
    {w : Reward F} (hw : Bounded w) {idx : F → ℕ} (inj : Injective idx)
    {I : Finset F} {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w C idx I t)
    (p : Plan C) (b : F → C) :
    score w (p.pull b) ≤ score w t + 2 * FieldSize C * FieldSize F ^ 2 * δ := by
  exact ThinBinets.template_bound hw inj pd big winner p b

theorem dense_bound {F : Type} [Field F] [Fintype F]
    {k : ℕ} (hk : 0 < k) {w : Reward F} (hw : Bounded w)
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} {δ : ℝ}
    (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w (Board k) idx I t) (r : Plan F) :
    score w r ≤ score w t + (2 / (k:ℝ) + 2 * (k:ℝ)^2 * δ) * FieldSize F ^ 2 := by
  exact ThinBinets.dense_bound hk hw inj pd big winner r

theorem trial_count {F : Type} [Fintype F]
    (C : Type) [Fintype C] (I : Finset F) :
    Fintype.card (Trial F C I) ≤
      3 ^ (Fintype.card C ^ 2) * (Fintype.card F ^ 2 * Fintype.card C ^ I.card) := by
  exact ThinBinets.trial_count C I

theorem search_exists {F : Type} [Field F] [Fintype F]
    (w : Reward F) (C : Type) [Fintype C] [Nonempty C]
    (idx : F → ℕ) (I : Finset F) :
    ∃ run : Trial F C I → Plan F, Tested w C idx I run ∧
      ∃ i, (∀ j, score w (run j) ≤ score w (run i)) ∧ Wins w C idx I (run i) := by
  exact ThinBinets.search_exists w C idx I

theorem dense_ratio {F : Type} [Field F] [Fintype F]
    {T D : F → F → ℝ} (hT : ∀ x y, 0 ≤ T x y ∧ T x y ≤ 1)
    (hD : SimpleDigraph D) {k : ℕ} (hk : 0 < k) {ε ρ : ℝ} (pe : 0 < ε)
    (fine : 192 ≤ ε * ρ * k)
    (dense : ρ * FieldSize F ^ 2 ≤ 16 * (totalWeight T + totalWeight D))
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} (long : 4*(k:ℝ)^6 ≤ I.card)
    {t : Plan F} (win : Wins (table T D) (Board k) idx I t) (s : Plan F) :
    (1-ε) * objective T D s ≤ objective T D t := by
  exact ThinBinets.dense_ratio hT hD hk pe fine dense inj long win s

theorem cousin_test {X : Type} (t : Tree3 X) (x y z : X) (h : t.cousin x y z) :
    query t.triangle.call x y z = 1 := by
  exact ThinBinets.cousin_test t x y z h

theorem completeness {X M J : Type} [Fintype M] [Fintype J]
    (B : Batch M X J) (p : Probe M) (k : ℕ) (f : X → ℕ) (t : Tree3 X) :
    2 * B.payoff p k f t - 1 ≤ B.value p t.triangle := by
  exact ThinBinets.completeness B p k f t

theorem iid_third (k : ℕ) (d : Law (Board k)) : iid d (query classify) = 1 / 3 := by
  exact ThinBinets.iid_third k d

theorem probe_bound {M X : Type} [Fintype M] {k : ℕ}
    {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    {t : Plan X} {f g : X → ℕ} (h : Represents t f g) {a : M → X} (hi : Injective a) :
    p.test a t ≤ 1 / 3 + 1 / (k:ℝ) + p.ties k (f ∘ a) + p.ties k (g ∘ a) := by
  exact ThinBinets.probe_bound mix hk h hi

theorem soundness {M X J : Type} [Fintype M] {k : ℕ} [Fintype J]
    [Fintype X] {p : Probe M} (mix : p.Mixes k) (hk : 0 < k)
    (B : Batch M X J)
    (no : ∀ f : X → ℕ, Injective f → ∃ t, B.payoff p k f t ≤ 3 / (k:ℝ))
    (t : Plan X) : B.value p t ≤ 1/3 + 13/(k:ℝ) := by
  exact ThinBinets.soundness mix hk B no t

theorem random_pair {M : Type} [Fintype M]
    {k : ℕ} (hk : 0 < k) (hm : 2 ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) {x y : M} (ne : x ≠ y) :
    (∑ π : Perm M, collision k (f ∘ π) x y) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  exact ThinBinets.random_pair hk hm h ne

theorem random_order {M : Type} [Fintype M]
    {k : ℕ} (p : Probe M) (hk : 0 < k)
    (hm : 2 ≤ Fintype.card M) (l : k ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) (a : Perm M → ℝ)
    (u : ∀ π, a π ≤ p.envelope k (f ∘ π)) :
    (∑ π, a π) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  exact ThinBinets.random_order p hk hm l h a u

theorem compile_tests {X I : Type} [Fintype I]
    {M : Type} [Fintype M] [Fintype X]
    {r : X → ℕ} (h : Injective r) (B : Batch M X I) (p : Probe M) :
    Triangular r (compiled r B p) ∧ ∀ t : Plan X, score (compiled r B p) t = B.value p t := by
  exact ThinBinets.compile_tests h B p

theorem palette (F : Type) [Fintype F] [Nonempty F] (w : Fin 3 → ℝ)
    (h : ∀ c, 0 ≤ w c) (b : ∑ c, w c ≤ 1) :
    ∃ m : F → Option (Fin 3), rounded w m := by
  exact ThinBinets.palette F w h b

theorem sparse_blow {X : Type} {F : Type} [Field F] [Fintype F] {w : Reward X} {r : X → ℕ}
    (h : Triangular r w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y)) :
    SparseSet (blow m) := by
  exact ThinBinets.sparse_blow h close

theorem rectangle {F : Type} [Field F] [Fintype F]
    {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Fin 3 → ℝ} {m : F → Option (Fin 3)} (h : rounded w m)
    (c : Fin 3) (A B : Cloud F → Bool) :
    |∑ u, ∑ v, if A u && B v then bit m c (crossKey u v) - w c else 0| ≤
      FieldSize (Cloud F)^2 * errorRate δ F := by
  exact ThinBinets.rectangle pd big h c A B

theorem distortion {X : Type} [Fintype X] {k : ℕ} {F : Type} [Field F] [Fintype F]
    {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ FieldSize F * δ^2)
    {w : Reward X} (b : Bounded w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y))
    (hk : 0 < k) (t : Plan (X × Cloud F)) :
    |score (blow m) t - score (liftWeight (Cloud F) w) t| ≤
      FieldSize (Cloud F)^2 * price k δ X F := by
  exact ThinBinets.distortion pd big b close hk t

theorem lift_plan {X : Type} [Fintype X]
    (Y : Type) [Fintype Y] (w : Reward X) (t : Plan X) :
    score (liftWeight Y w) (t.pull Prod.fst) = FieldSize Y ^ 2 * score w t := by
  exact ThinBinets.lift_plan Y w t

theorem project_plan {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty Y] {w : Reward X} (z : ∀ x c, w x x c = 0)
    (t : Plan (X × Y)) :
    ∃ a : Plan X, score (liftWeight Y w) t ≤ FieldSize Y ^ 2 * score w a := by
  exact ThinBinets.project_plan z t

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
  exact ThinBinets.thin_gap mix B hr hk hK h sz

end ThinBinetsChallenge
