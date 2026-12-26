import Mathlib

/-!
Exact word-reader identities used by the protected-template argument.
Rewards may be vectors of integer edge counts, or any additive commutative
group.  No probabilistic assertion or local limit theorem is assumed here.
-/

namespace IndelSpectra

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

end IndelSpectra
