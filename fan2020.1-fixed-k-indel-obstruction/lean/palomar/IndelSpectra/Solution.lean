import IndelSpectra.Main

namespace IndelSpectraChallenge

noncomputable section
open scoped BigOperators

/-- Mass of a finite set under a real nonnegative weight function. -/
def mass {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) : ℝ := ∑ x ∈ s, p x

/-- A finite mixture of conditional point masses. -/
def mixtureMass {Ω : Type*} (s : Finset Ω) (p k : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, p x * k x

/-- The exact fair-binomial point probability. -/
def fairBinomial (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2 : ℝ)^n

/-- Product of the independent coordinate-binomial point probabilities. -/
def coinKernel {ι : Type*} [Fintype ι] (n r : ι → ℕ) : ℝ :=
  ∏ j, fairBinomial (n j) (r j)

/-- Common mass on a finite set. The full countable overlap is its supremum. -/
def overlapOn {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, min (p x) (q x)

/-- Error-sum contribution of a randomized binary test, with output-2 probability t. -/
def testErrorOn {Ω : Type*} (s : Finset Ω) (p q t : Ω → ℝ) : ℝ :=
  ∑ x ∈ s, (p x * t x + q x * (1 - t x))

/-- Pointwise mass extracted at each member of a finite list of atom slots. -/
def extracted {Ω J : Type*} [DecidableEq Ω] [Fintype J]
    (atom : J → Ω) (α : ℝ) (x : Ω) : ℝ :=
  ∑ j, if atom j = x then α else 0


variable {Ω : Type*} [DecidableEq Ω]

theorem mass_nonneg (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) : 0 ≤ mass s p := by
  exact IndelSpectra.mass_nonneg s p hp

theorem mass_mono {s t : Finset Ω} {p : Ω → ℝ}
    (hst : s ⊆ t) (hp : ∀ x ∈ t, 0 ≤ p x) : mass s p ≤ mass t p := by
  exact IndelSpectra.mass_mono hst hp

theorem tail_mass_mul_le (s bad : Finset Ω) (p g : Ω → ℝ) (a : ℝ)
    (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x) :
    a * mass bad p ≤ ∑ x ∈ s, p x * g x := by
  exact IndelSpectra.tail_mass_mul_le s bad p g a hbad hp hg hlarge

theorem tail_mass_le (s bad : Finset Ω) (p g : Ω → ℝ) (a M : ℝ)
    (ha : 0 < a) (hbad : bad ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hg : ∀ x ∈ s, 0 ≤ g x) (hlarge : ∀ x ∈ bad, a ≤ g x)
    (hM : (∑ x ∈ s, p x * g x) ≤ M) : mass bad p ≤ M / a := by
  exact IndelSpectra.tail_mass_le s bad p g a M ha hbad hp hg hlarge hM

theorem good_intersection (s u v : Finset Ω) (p : Ω → ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) : (1 : ℝ)/2 ≤ mass (u ∩ v) p := by
  exact IndelSpectra.good_intersection s u v p hu hv hp hs hU hV

theorem mixture_lower (s good : Finset Ω) (p k : Ω → ℝ) (c : ℝ)
    (hgood : good ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hk : ∀ x ∈ s, 0 ≤ k x) (hlocal : ∀ x ∈ good, c ≤ k x) :
    mass good p * c ≤ mixtureMass s p k := by
  exact IndelSpectra.mixture_lower s good p k c hgood hp hk hlocal

theorem finite_square_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ z ∈ t, q z * x z)^2 ≤ ∑ z ∈ t, q z * (x z)^2 := by
  exact IndelSpectra.finite_square_jensen t q x hq h1

theorem centered_jensen {Ξ : Type*} (t : Finset Ξ) (q x : Ξ → ℝ) (u : ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    ((∑ z ∈ t, q z * x z) - u)^2 ≤ ∑ z ∈ t, q z * (x z-u)^2 := by
  exact IndelSpectra.centered_jensen t q x u hq h1

theorem vector_centered_jensen {Ξ ι : Type*} [Fintype ι]
    (t : Finset Ξ) (q : Ξ → ℝ) (x : Ξ → ι → ℝ) (u : ι → ℝ)
    (hq : ∀ z ∈ t, 0 ≤ q z) (h1 : (∑ z ∈ t, q z) = 1) :
    (∑ j, ((∑ z ∈ t, q z*x z j)-u j)^2) ≤
      ∑ z ∈ t, q z * ∑ j, (x z j-u j)^2 := by
  exact IndelSpectra.vector_centered_jensen t q x u hq h1

theorem extracted_le {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α)
    (hp : ∀ x, 0 ≤ p x) (hatom : ∀ j, η ≤ p (atom j))
    (hbudget : (Fintype.card J : ℝ)*α ≤ η) (x : Ω) :
    extracted atom α x ≤ p x := by
  exact IndelSpectra.extracted_le atom p α η hα hp hatom hbudget x

theorem extracted_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (α : ℝ) (hα : 0 ≤ α) (x : Ω) : 0 ≤ extracted atom α x := by
  exact IndelSpectra.extracted_nonneg atom α hα x

theorem residual_nonneg {J : Type*} [Fintype J] (atom : J → Ω)
    (p : Ω → ℝ) (α η : ℝ) (hα : 0 ≤ α) (hp : ∀ x, 0 ≤ p x)
    (hatom : ∀ j, η ≤ p (atom j)) (hbudget : (Fintype.card J : ℝ)*α ≤ η)
    (x : Ω) : 0 ≤ p x - extracted atom α x := by
  exact IndelSpectra.residual_nonneg atom p α η hα hp hatom hbudget x

theorem fairBinomial_nonneg (n k : ℕ) : 0 ≤ fairBinomial n k := by
  exact IndelSpectra.fairBinomial_nonneg n k

theorem fairBinomial_normalized (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), fairBinomial n k) = 1 := by
  exact IndelSpectra.fairBinomial_normalized n

theorem fairBinomial_mode (n k : ℕ) : fairBinomial n k ≤ fairBinomial n (n/2) := by
  exact IndelSpectra.fairBinomial_mode n k

theorem fairBinomial_ratio (n k : ℕ) :
    fairBinomial n (k+1) * ((k+1 : ℕ) : ℝ) =
      fairBinomial n k * ((n-k : ℕ) : ℝ) := by
  exact IndelSpectra.fairBinomial_ratio n k

theorem window_mass_le_mode (n : ℕ) (t : Finset ℕ) :
    (∑ k ∈ t, fairBinomial n k) ≤ (t.card : ℝ)*fairBinomial n (n/2) := by
  exact IndelSpectra.window_mass_le_mode n t

theorem log_one_sub_lower {x : ℝ} (h0 : 0 ≤ x) (hhalf : x ≤ 1/2) :
    -2*x ≤ Real.log (1-x) := by
  exact IndelSpectra.log_one_sub_lower h0 hhalf

theorem product_one_sub_lower {ι : Type*} (t : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ t, 0 ≤ x i) (hxhalf : ∀ i ∈ t, x i ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ t, x i) ≤ ∏ i ∈ t, (1-x i) := by
  exact IndelSpectra.product_one_sub_lower t x hx0 hxhalf

theorem coinKernel_lower {ι : Type*} [Fintype ι] (n r : ι → ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hlocal : ∀ j, c ≤ fairBinomial (n j) (r j)) :
    c^(Fintype.card ι) ≤ coinKernel n r := by
  exact IndelSpectra.coinKernel_lower n r c hc hlocal

theorem finite_smoothing {ι : Type*} [Fintype ι]
    (s u v : Finset Ω) (p : Ω → ℝ) (n r : Ω → ι → ℕ) (c : ℝ)
    (hu : u ⊆ s) (hv : v ⊆ s) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : mass s p = 1) (hU : (3 : ℝ)/4 ≤ mass u p)
    (hV : (3 : ℝ)/4 ≤ mass v p) (hc : 0 ≤ c)
    (hlocal : ∀ x ∈ u ∩ v, ∀ j, c ≤ fairBinomial (n x j) (r x j)) :
    (1 : ℝ)/2*c^(Fintype.card ι) ≤
      mixtureMass s p (fun x => coinKernel (n x) (r x)) := by
  exact IndelSpectra.finite_smoothing s u v p n r c hu hv hp hs hU hV hc hlocal

theorem box_overlap (s : Finset Ω) (p q : Ω → ℝ) (a : ℝ)
    (hp : ∀ x ∈ s, a ≤ p x) (hq : ∀ x ∈ s, a ≤ q x) :
    (s.card : ℝ)*a ≤ overlapOn s p q := by
  exact IndelSpectra.box_overlap s p q a hp hq

theorem test_pointwise {p q t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min p q ≤ p*t + q*(1-t) := by
  exact IndelSpectra.test_pointwise ht0 ht1

theorem testing_error_sum (s : Finset Ω) (p q t : Ω → ℝ)
    (ht0 : ∀ x ∈ s, 0 ≤ t x) (ht1 : ∀ x ∈ s, t x ≤ 1) :
    overlapOn s p q ≤ testErrorOn s p q t := by
  exact IndelSpectra.testing_error_sum s p q t ht0 ht1

theorem mixture_overlap_lower {J : Type*} (t : Finset J) (w : J → ℝ)
    (a b : J → ℝ) (δ : ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (ha : ∀ j ∈ t, δ ≤ a j) (hb : ∀ j ∈ t, δ ≤ b j) :
    (∑ j ∈ t, w j)*δ ≤ ∑ j ∈ t, min (w j*a j) (w j*b j) := by
  exact IndelSpectra.mixture_overlap_lower t w a b δ hw ha hb

theorem common_product {J : Type*} (t : Finset J) (p q r : J → ℝ)
    (hr0 : ∀ j ∈ t, 0 ≤ r j) (hrp : ∀ j ∈ t, r j ≤ p j)
    (hrq : ∀ j ∈ t, r j ≤ q j) :
    (∏ j ∈ t, r j) ≤ min (∏ j ∈ t, p j) (∏ j ∈ t, q j) := by
  exact IndelSpectra.common_product t p q r hr0 hrp hrq

theorem scale_cancellation {N b c : ℝ} (hN : 0 < N) :
    (N*b)*(c/N) = b*c := by
  exact IndelSpectra.scale_cancellation hN




def wordEnd {A S : Type*} (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => wordEnd step (step s a) w

def wordReward {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) : List A → G
  | [] => 0
  | a :: w => emit s a + wordReward step emit (step s a) w

def wordScan {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (w : List A) : S × G :=
  (wordEnd step s w, wordReward step emit s w)

theorem wordEnd_append {A S : Type*} (step : S → A → S)
    (s : S) (u v : List A) :
    wordEnd step s (u ++ v) = wordEnd step (wordEnd step s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, wordEnd, ih]

theorem wordReward_append {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (u v : List A) :
    wordReward step emit s (u ++ v) =
      wordReward step emit s u + wordReward step emit (wordEnd step s u) v := by
  induction u generalizing s with
  | nil => simp [wordReward, wordEnd]
  | cons a u ih => simp only [List.cons_append, wordReward, wordEnd, ih, add_assoc]

theorem wordScan_append {A S G : Type*} [AddMonoid G]
    (step : S → A → S) (emit : S → A → G) (s : S) (u v : List A) :
    wordScan step emit s (u ++ v) =
      (wordEnd step (wordEnd step s u) v,
       wordReward step emit s u + wordReward step emit (wordEnd step s u) v) := by
  simp only [wordScan, wordEnd_append, wordReward_append]

/-- A reset marker and two loops make a replacement independent of both
surrounding contexts.  In the application, `G = I → ℤ` and `delta` is one
coordinate basis vector. -/
theorem protected_loop_difference {A S G : Type*} [AddCommGroup G]
    (step : S → A → S) (emit : S → A → G)
    (s q : S) (marker u v pre post : List A) (delta : G)
    (hreset : ∀ r, wordEnd step r marker = s)
    (hu : wordEnd step s u = s) (hv : wordEnd step s v = s)
    (hdiff : wordReward step emit s v - wordReward step emit s u = delta) :
    wordReward step emit q (pre ++ marker ++ v ++ marker ++ post) -
      wordReward step emit q (pre ++ marker ++ u ++ marker ++ post) = delta := by
  simp only [wordReward_append, wordEnd_append, hreset, hu, hv]
  calc
    _ = wordReward step emit s v - wordReward step emit s u := by abel
    _ = delta := hdiff

theorem protected_loop_endpoint {A S : Type*}
    (step : S → A → S) (s q : S) (marker u v pre post : List A)
    (hreset : ∀ r, wordEnd step r marker = s) :
    wordEnd step q (pre ++ marker ++ v ++ marker ++ post) =
      wordEnd step q (pre ++ marker ++ u ++ marker ++ post) := by
  simp only [wordEnd_append, hreset]

/-- A block replacement with a state-independent reward increment. -/
structure WordReplacement (A G : Type*) where
  left : List A
  right : List A
  delta : G
  chosen : Bool

namespace WordReplacement

def selected {A G : Type*} (p : WordReplacement A G) : List A :=
  if p.chosen then p.right else p.left

def increment {A G : Type*} [Zero G] (p : WordReplacement A G) : G :=
  if p.chosen then p.delta else 0

end WordReplacement

/-- Simultaneous switches add their increments exactly, even when arbitrary
residual blocks are interspersed.  A residual block uses equal left/right
words and zero increment. -/
theorem many_word_replacements {A S G : Type*} [AddCommGroup G]
    (step : S → A → S) (emit : S → A → G)
    (pairs : List (WordReplacement A G)) (q : S)
    (hend : ∀ p ∈ pairs, ∀ r,
      wordEnd step r p.right = wordEnd step r p.left)
    (hrew : ∀ p ∈ pairs, ∀ r,
      wordReward step emit r p.right = wordReward step emit r p.left + p.delta) :
    wordEnd step q (pairs.map WordReplacement.selected).flatten =
        wordEnd step q (pairs.map WordReplacement.left).flatten ∧
    wordReward step emit q (pairs.map WordReplacement.selected).flatten =
      wordReward step emit q (pairs.map WordReplacement.left).flatten +
        (pairs.map WordReplacement.increment).sum := by
  induction pairs generalizing q with
  | nil => simp [wordEnd, wordReward]
  | cons p ps ih =>
      have hendp := hend p (by simp)
      have hrewp := hrew p (by simp)
      have hendps : ∀ x ∈ ps, ∀ r,
          wordEnd step r x.right = wordEnd step r x.left := by
        intro x hx r
        exact hend x (by simp [hx]) r
      have hrewps : ∀ x ∈ ps, ∀ r,
          wordReward step emit r x.right = wordReward step emit r x.left + x.delta := by
        intro x hx r
        exact hrew x (by simp [hx]) r
      have ht := ih (wordEnd step q p.left) hendps hrewps
      have hpEnd : wordEnd step q p.selected = wordEnd step q p.left := by
        cases hc : p.chosen <;> simp [WordReplacement.selected, hc, hendp]
      have hpReward : wordReward step emit q p.selected =
          wordReward step emit q p.left + p.increment := by
        cases hc : p.chosen <;>
          simp [WordReplacement.selected, WordReplacement.increment, hc, hrewp]
      simp only [List.map_cons, List.flatten_cons, List.sum_cons,
        wordEnd_append, wordReward_append, hpEnd]
      constructor
      · exact ht.1
      · rw [hpReward, ht.2]
        abel

/-- Indicator vector of one edge or state. -/
def basisCount {I : Type*} [DecidableEq I] (i : I) : I → ℤ :=
  fun j => if j = i then 1 else 0

/-- The edge counts of the literal run through a labelled directed graph. -/
def walkCounts {A S : Type*} [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A) : S × A → ℤ :=
  wordReward step (fun r a => basisCount (r, a)) s w

def flowBoundary {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (c : S × A → ℤ) (v : S) : ℤ :=
  ∑ e, c e * ((if v = e.1 then 1 else 0) - (if v = step e.1 e.2 then 1 else 0))

theorem flowBoundary_zero {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (v : S) :
    flowBoundary step (fun _ => 0) v = 0 := by
  simp [flowBoundary]

theorem flowBoundary_add {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq S] (step : S → A → S) (c d : S × A → ℤ) (v : S) :
    flowBoundary step (c + d) v = flowBoundary step c v + flowBoundary step d v := by
  simp [flowBoundary, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem flowBoundary_basis {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (a : A) (v : S) :
    flowBoundary step (basisCount (s, a)) v =
      (if v = s then 1 else 0) - (if v = step s a then 1 else 0) := by
  simp [flowBoundary, basisCount, ite_mul]

/-- The balance equation is obtained from actual word counts, by telescoping. -/
theorem walkCounts_boundary {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A) (v : S) :
    flowBoundary step (walkCounts step s w) v =
      (if v = s then 1 else 0) - (if v = wordEnd step s w then 1 else 0) := by
  induction w generalizing s with
  | nil => simp [walkCounts, wordReward, wordEnd, flowBoundary]
  | cons a w ih =>
      change flowBoundary step (basisCount (s, a) + walkCounts step (step s a) w) v = _
      rw [flowBoundary_add, flowBoundary_basis, ih]
      simp only [wordEnd]
      abel

theorem closed_walk_circulation {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (step : S → A → S) (s : S) (w : List A)
    (hclosed : wordEnd step s w = s) :
    ∀ v, flowBoundary step (walkCounts step s w) v = 0 := by
  intro v
  rw [walkCounts_boundary, hclosed]
  exact sub_self _

/-! The literal suffix reader for k-mers.  A state stores the preceding
`width = k - 1` letters in reverse order. -/

def suffixStepCore {A : Type*} (width : ℕ) (s : List A) (a : A) : List A :=
  (a :: s).take width

theorem take_append_truncated {A : Type*} (width : ℕ) (u v : List A) :
    (u ++ v.take width).take width = (u ++ v).take width := by
  simp [List.take_append, List.take_take,
    Nat.min_eq_left (Nat.sub_le width u.length),
    Nat.min_eq_right (Nat.sub_le width u.length)]

/-- This identifies the automaton state with the actual suffix of a word. -/
theorem suffix_reader_formula {A : Type*} (width : ℕ) (s w : List A) :
    wordEnd (suffixStepCore width) (s.take width) w =
      (w.reverse ++ s).take width := by
  induction w generalizing s with
  | nil => simp [wordEnd]
  | cons a w ih =>
      change wordEnd (suffixStepCore width) ((a :: s.take width).take width) w = _
      rw [ih]
      simpa [List.reverse_cons, List.append_assoc] using
        take_append_truncated width (w.reverse ++ [a]) s

def SuffixState (A : Type*) (width : ℕ) := {s : List A // s.length = width}

def suffixStep {A : Type*} (width : ℕ) (s : SuffixState A width) (a : A) :
    SuffixState A width :=
  ⟨suffixStepCore width s.val a, by simp [suffixStepCore, s.property]⟩

def constantSuffix {A : Type*} (width : ℕ) (a : A) : SuffixState A width :=
  ⟨List.replicate width a, by simp⟩

theorem suffix_end_value {A : Type*} (width : ℕ)
    (s : SuffixState A width) (w : List A) :
    (wordEnd (suffixStep width) s w).val = wordEnd (suffixStepCore width) s.val w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      change (wordEnd (suffixStep width) (suffixStep width s a) w).val =
        wordEnd (suffixStepCore width) (suffixStepCore width s.val a) w
      exact ih (suffixStep width s a)

/-- The actual constant marker erases every possible preceding suffix. -/
theorem constant_marker_resets {A : Type*} (width length : ℕ) (a : A)
    (hlen : width ≤ length) (s : SuffixState A width) :
    wordEnd (suffixStep width) s (List.replicate length a) = constantSuffix width a := by
  apply Subtype.ext
  rw [suffix_end_value]
  have hs : s.val.take width = s.val := List.take_of_length_le (le_of_eq s.property)
  have hr := suffix_reader_formula width s.val (List.replicate length a)
  rw [hs] at hr
  simpa [constantSuffix, List.reverse_replicate, List.take_append,
    Nat.min_eq_left hlen, Nat.sub_eq_zero_of_le hlen] using hr

/-- A suffix state followed by its next character is the literal k-word.
Using a coordinate feature as `feature` gives the projected spectrum reader. -/
def kmerEmission {A G : Type*} (width : ℕ) (feature : List A → G)
    (s : SuffixState A width) (a : A) : G := feature (s.val.reverse ++ [a])

theorem emitted_word_length {A : Type*} (width : ℕ)
    (s : SuffixState A width) (a : A) :
    (s.val.reverse ++ [a]).length = width + 1 := by
  simp [s.property]

/-- Concrete de Bruijn specialization of the protected-template identity. -/
theorem kmer_template_difference {A G : Type*} [AddCommGroup G]
    (width length : ℕ) (a : A) (hlen : width ≤ length)
    (feature : List A → G) (q : SuffixState A width)
    (u v pre post : List A) (delta : G)
    (hu : wordEnd (suffixStep width) (constantSuffix width a) u = constantSuffix width a)
    (hv : wordEnd (suffixStep width) (constantSuffix width a) v = constantSuffix width a)
    (hdiff : wordReward (suffixStep width) (kmerEmission width feature)
        (constantSuffix width a) v -
      wordReward (suffixStep width) (kmerEmission width feature)
        (constantSuffix width a) u = delta) :
    wordReward (suffixStep width) (kmerEmission width feature) q
        (pre ++ List.replicate length a ++ v ++ List.replicate length a ++ post) -
      wordReward (suffixStep width) (kmerEmission width feature) q
        (pre ++ List.replicate length a ++ u ++ List.replicate length a ++ post) = delta := by
  exact protected_loop_difference (suffixStep width) (kmerEmission width feature)
    (constantSuffix width a) q (List.replicate length a) u v pre post delta
    (constant_marker_resets width length a hlen) hu hv hdiff

end
end IndelSpectraChallenge
