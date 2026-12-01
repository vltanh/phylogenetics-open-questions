import Mathlib.Data.Real.Basic

namespace PaparaErasureChallenge

/-- `true` represents A; `false` represents any one fixed other base, such as C. -/
abbrev Word := List Bool

inductive Step where
  | keep (base : Bool)
  | discard (base : Bool)
  | gap
  deriving DecidableEq, Repr

abbrev Trace := List Step

def countBase (base : Bool) : Word → ℕ
  | [] => 0
  | b :: q => (if b = base then 1 else 0) + countBase base q

def query : Trace → Word
  | [] => []
  | Step.keep b :: t => b :: query t
  | Step.discard b :: t => b :: query t
  | Step.gap :: t => query t

def kept (base : Bool) : Trace → ℕ
  | [] => 0
  | Step.keep b :: t => (if b = base then 1 else 0) + kept base t
  | _ :: t => kept base t

def discarded (base : Bool) : Trace → ℕ
  | [] => 0
  | Step.discard b :: t => (if b = base then 1 else 0) + discarded base t
  | _ :: t => discarded base t

def gaps : Trace → ℕ
  | [] => 0
  | Step.gap :: t => 1 + gaps t
  | _ :: t => gaps t

/-- Each internal reference-gap run pays 2 for its first base and 1 thereafter. -/
def gapRuns (previousGap : Bool) : Trace → ℕ
  | [] => 0
  | Step.gap :: t => (if previousGap then 0 else 1) + gapRuns true t
  | _ :: t => gapRuns false t

def gapCharge (t : Trace) : ℕ := gaps t + gapRuns false t

def span (t : Trace) : ℕ := kept true t + kept false t + gaps t

/-- Reference prefix/suffix overhangs are implicit and free. -/
def Valid (q : Word) (m : ℕ) (t : Trace) : Prop := query t = q ∧ span t ≤ m

def cost (mismatch insertion : ℝ) (t : Trace) : ℝ :=
  mismatch * kept false t + insertion * (discarded true t + discarded false t) + gapCharge t

def PrimaryOptimal (q : Word) (m : ℕ) (mismatch insertion : ℝ) (t : Trace) : Prop :=
  Valid q m t ∧ ∀ u, Valid q m u → cost mismatch insertion t ≤ cost mismatch insertion u

/-- Retain the first `a` A bases and the first `b` non-A bases. -/
def select : Word → ℕ → ℕ → Trace
  | [], _, _ => []
  | true :: q, 0, b => Step.discard true :: select q 0 b
  | true :: q, a + 1, b => Step.keep true :: select q a b
  | false :: q, a, 0 => Step.discard false :: select q a 0
  | false :: q, a, b + 1 => Step.keep false :: select q a b

def goodCapacity (q : Word) (m : ℕ) := min (countBase true q) m

def badCapacity (q : Word) (m : ℕ) :=
  min (countBase false q) (m - goodCapacity q m)

def erasedTrace (q : Word) (m : ℕ) := select q (goodCapacity q m) 0

def fullTrace (q : Word) (m : ℕ) := select q (goodCapacity q m) (badCapacity q m)

/-- Placement/reference likelihood ratio in the repeated-reference-pattern family. -/
def retainedLikelihood (pA pC : ℝ) (t : Trace) : ℝ :=
  pA ^ kept true t * pC ^ kept false t

/-- Add null-model factors for every discarded, still-observed query base. -/
def fullLikelihood (pA pC nullA nullC : ℝ) (t : Trace) : ℝ :=
  retainedLikelihood pA pC t * nullA ^ discarded true t * nullC ^ discarded false t

/-- A JC pruning message is `(weight(A), weight(C))`; G,T have the C weight. -/
abbrev Message := ℝ × ℝ

noncomputable def jcStep (x : ℝ) (v : Message) : Message :=
  (((1 + 3*x) * v.1 + 3*(1-x) * v.2) / 4,
   ((1-x) * v.1 + (3+x) * v.2) / 4)

def joinMsg (u v : Message) : Message := (u.1*v.1, u.2*v.2)

inductive JCExpr where
  | leaf
  | edge (x : ℝ) (nonneg : 0 ≤ x) (atMostOne : x ≤ 1) (child : JCExpr)
  | join (left right : JCExpr)

noncomputable def message : JCExpr → Message
  | .leaf => (1, 0)
  | .edge x _ _ child => jcStep x (message child)
  | .join left right => joinMsg (message left) (message right)

def MessageValid (v : Message) : Prop := 0 < v.1 ∧ 0 ≤ v.2 ∧ v.2 ≤ v.1

noncomputable def probA (v : Message) : ℝ := v.1 / (v.1 + 3*v.2)
noncomputable def probC (v : Message) : ℝ := v.2 / (v.1 + 3*v.2)


theorem count_query (base : Bool) (t : Trace) :
    countBase base (query t) = kept base t + discarded base t := by
  sorry

theorem select_query (q : Word) (a b : ℕ) : query (select q a b) = q := by
  sorry

theorem select_counts (q : Word) (a b : ℕ) :
    kept true (select q a b) = min a (countBase true q) ∧
    kept false (select q a b) = min b (countBase false q) ∧
    gaps (select q a b) = 0 ∧ gapRuns false (select q a b) = 0 := by
  sorry

theorem select_valid (q : Word) (m a b : ℕ)
    (ha : a ≤ countBase true q) (hb : b ≤ countBase false q) (hm : a + b ≤ m) :
    Valid q m (select q a b) := by
  sorry

theorem gapRuns_zero (t : Trace) : gaps t = 0 → ∀ p, gapRuns p t = 0 := by
  sorry

theorem gapCharge_eq_zero_iff (t : Trace) : gapCharge t = 0 ↔ gaps t = 0 := by
  sorry

theorem capacities (q : Word) (m : ℕ) :
    goodCapacity q m ≤ countBase true q ∧ goodCapacity q m ≤ m ∧
    badCapacity q m ≤ countBase false q ∧
    goodCapacity q m + badCapacity q m = min (countBase true q + countBase false q) m := by
  sorry

theorem erased_valid (q : Word) (m : ℕ) : Valid q m (erasedTrace q m) := by
  sorry

theorem full_valid (q : Word) (m : ℕ) : Valid q m (fullTrace q m) := by
  sorry

theorem valid_bounds {q : Word} {m : ℕ} {t : Trace} (ht : Valid q m t) :
    kept true t ≤ goodCapacity q m ∧
    kept true t + kept false t ≤ goodCapacity q m + badCapacity q m ∧
    countBase true q = kept true t + discarded true t ∧
    countBase false q = kept false t + discarded false t := by
  sorry

theorem erased_counts (q : Word) (m : ℕ) :
    kept true (erasedTrace q m) = goodCapacity q m ∧
    kept false (erasedTrace q m) = 0 ∧ gapCharge (erasedTrace q m) = 0 := by
  sorry

theorem full_counts (q : Word) (m : ℕ) :
    kept true (fullTrace q m) = goodCapacity q m ∧
    kept false (fullTrace q m) = badCapacity q m ∧ gapCharge (fullTrace q m) = 0 := by
  sorry

theorem erase_excess {q : Word} {m : ℕ} {t : Trace}
    (ht : Valid q m t) (δ «λ» : ℝ) :
    cost δ «λ» t - cost δ «λ» (erasedTrace q m) =
      «λ» * ((goodCapacity q m : ℝ) - kept true t) +
      (δ - «λ») * kept false t + gapCharge t := by
  sorry

theorem full_excess {q : Word} {m : ℕ} {t : Trace}
    (ht : Valid q m t) (δ «λ» : ℝ) :
    cost δ «λ» t - cost δ «λ» (fullTrace q m) =
      δ * ((goodCapacity q m : ℝ) - kept true t) +
      («λ» - δ) * ((goodCapacity q m : ℝ) + badCapacity q m -
        (kept true t + kept false t)) + gapCharge t := by
  sorry

theorem erased_optimal {q : Word} {m : ℕ} {δ «λ» : ℝ}
    («hλ» : 0 ≤ «λ») (hδ : «λ» ≤ δ) : PrimaryOptimal q m δ «λ» (erasedTrace q m) := by
  sorry

theorem full_optimal {q : Word} {m : ℕ} {δ «λ» : ℝ}
    (hδ : 0 ≤ δ) («hλ» : δ ≤ «λ») : PrimaryOptimal q m δ «λ» (fullTrace q m) := by
  sorry

theorem tied_primary_iff {q : Word} {m : ℕ} {t : Trace} {«λ» : ℝ}
    («hλ» : 0 < «λ») (ht : Valid q m t) :
    PrimaryOptimal q m «λ» «λ» t ↔
      kept true t = goodCapacity q m ∧ gapCharge t = 0 := by
  sorry

theorem expensive_mismatch_iff {q : Word} {m : ℕ} {t : Trace} {δ «λ» : ℝ}
    («hλ» : 0 < «λ») (hδ : «λ» < δ) (ht : Valid q m t) :
    PrimaryOptimal q m δ «λ» t ↔
      kept true t = goodCapacity q m ∧ kept false t = 0 ∧ gapCharge t = 0 := by
  sorry

theorem cheap_mismatch_iff {q : Word} {m : ℕ} {t : Trace} {δ «λ» : ℝ}
    (hδ : 0 < δ) («hλ» : δ < «λ») (ht : Valid q m t) :
    PrimaryOptimal q m δ «λ» t ↔
      kept true t = goodCapacity q m ∧ kept false t = badCapacity q m ∧ gapCharge t = 0 := by
  sorry

theorem every_tied_retention (q : Word) (m j : ℕ) {«λ» : ℝ} («hλ» : 0 < «λ»)
    (hj : j ≤ badCapacity q m) :
    ∃ t, PrimaryOptimal q m «λ» «λ» t ∧ kept false t = j := by
  sorry

theorem zero_kept_bad_iff_likelihood_best {q : Word} {m : ℕ} {t : Trace}
    {«λ» pA pC : ℝ} («hλ» : 0 < «λ») (hA : 0 < pA) (hC0 : 0 ≤ pC) (hC1 : pC < 1)
    (ht : PrimaryOptimal q m «λ» «λ» t) :
    (∀ u, PrimaryOptimal q m «λ» «λ» u → retainedLikelihood pA pC u ≤ retainedLikelihood pA pC t)
      ↔ kept false t = 0 := by
  sorry

theorem global_erasure {Θ : Type*} {q : Word} {m : ℕ} {t : Trace}
    {«λ» : ℝ} (pA pC : Θ → ℝ) («hλ» : 0 < «λ»)
    (hA : ∀ θ, 0 < pA θ) (hC0 : ∀ θ, 0 ≤ pC θ) (hC1 : ∀ θ, pC θ < 1)
    (θ : Θ) (ht : PrimaryOptimal q m «λ» «λ» t)
    (hbest : ∀ u θ', PrimaryOptimal q m «λ» «λ» u →
      retainedLikelihood (pA θ') (pC θ') u ≤ retainedLikelihood (pA θ) (pC θ) t) :
    kept false t = 0 := by
  sorry

theorem full_likelihood_tied_formula {q : Word} {m : ℕ} {t : Trace}
    {«λ» pA pC nullA nullC : ℝ} («hλ» : 0 < «λ») (ht : PrimaryOptimal q m «λ» «λ» t) :
    fullLikelihood pA pC nullA nullC t =
      pA ^ goodCapacity q m * pC ^ kept false t *
      nullA ^ (countBase true q - goodCapacity q m) *
      nullC ^ (countBase false q - kept false t) := by
  sorry

theorem null_factorization (a b k j : ℕ) (hk : k ≤ a) (hj : j ≤ b)
    (pA pC nullA nullC : ℝ) (hA : nullA ≠ 0) (hC : nullC ≠ 0) :
    pA^k * pC^j * nullA^(a-k) * nullC^(b-j) =
      nullA^a * nullC^b * (pA/nullA)^k * (pC/nullC)^j := by
  sorry

theorem full_likelihood_neutral {q : Word} {m : ℕ} {t u : Trace}
    {«λ» pA pC nullA : ℝ} («hλ» : 0 < «λ»)
    (ht : PrimaryOptimal q m «λ» «λ» t) (hu : PrimaryOptimal q m «λ» «λ» u) :
    fullLikelihood pA pC nullA pC t = fullLikelihood pA pC nullA pC u := by
  sorry

theorem jcStep_valid {x : ℝ} {v : Message} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hv : MessageValid v) : MessageValid (jcStep x v) := by
  sorry

theorem join_valid {u v : Message} (hu : MessageValid u) (hv : MessageValid v) :
    MessageValid (joinMsg u v) := by
  sorry

theorem message_valid (e : JCExpr) : MessageValid (message e) := by
  sorry

theorem jc_probability_bounds (e : JCExpr) :
    0 < probA (message e) ∧ 0 ≤ probC (message e) ∧ probC (message e) ≤ 1/4 := by
  sorry

theorem jc_likelihood_bound (e : JCExpr) (k j : ℕ) :
    probA (message e)^k * probC (message e)^j ≤ probA (message e)^k * (1/4)^j := by
  sorry

theorem jc_zero_edge_parameter (e : JCExpr) :
    probA (jcStep 0 (message e)) = 1/4 ∧ probC (jcStep 0 (message e)) = 1/4 := by
  sorry

end PaparaErasureChallenge
