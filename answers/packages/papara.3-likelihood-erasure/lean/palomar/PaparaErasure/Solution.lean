import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
  induction t with
  | nil => simp [query, countBase, kept, discarded]
  | cons s t ih =>
    cases s <;> simp [query, countBase, kept, discarded, ih] <;> omega

 theorem select_query (q : Word) (a b : ℕ) : query (select q a b) = q := by
  induction q generalizing a b with
  | nil => simp [select, query]
  | cons c q ih =>
    cases c
    · cases b <;> simp [select, query, ih]
    · cases a <;> simp [select, query, ih]

 theorem select_counts (q : Word) (a b : ℕ) :
    kept true (select q a b) = min a (countBase true q) ∧
    kept false (select q a b) = min b (countBase false q) ∧
    gaps (select q a b) = 0 ∧ gapRuns false (select q a b) = 0 := by
  induction q generalizing a b with
  | nil => simp [select, kept, gaps, gapRuns, countBase]
  | cons c q ih =>
    cases c
    · cases b with
      | zero => simpa [select, kept, gaps, gapRuns, countBase] using ih a 0
      | succ b =>
        rcases ih a b with ⟨ha, hb, hg, hr⟩
        simp [select, kept, gaps, gapRuns, countBase, ha, hb, hg, hr] <;> omega
    · cases a with
      | zero => simpa [select, kept, gaps, gapRuns, countBase] using ih 0 b
      | succ a =>
        rcases ih a b with ⟨ha, hb, hg, hr⟩
        simp [select, kept, gaps, gapRuns, countBase, ha, hb, hg, hr] <;> omega

 theorem select_valid (q : Word) (m a b : ℕ)
    (ha : a ≤ countBase true q) (hb : b ≤ countBase false q) (hm : a + b ≤ m) :
    Valid q m (select q a b) := by
  rcases select_counts q a b with ⟨hka,hkb,hg,_⟩
  constructor
  · exact select_query q a b
  · unfold span
    rw [hka, hkb, hg]
    simpa [Nat.min_eq_left ha, Nat.min_eq_left hb] using hm

 theorem gapRuns_zero (t : Trace) : gaps t = 0 → ∀ p, gapRuns p t = 0 := by
  induction t with
  | nil => intro h p; rfl
  | cons s t ih =>
    intro h p
    cases s with
    | keep b => exact ih h false
    | discard b => exact ih h false
    | gap => simp [gaps] at h

 theorem gapCharge_eq_zero_iff (t : Trace) : gapCharge t = 0 ↔ gaps t = 0 := by
  constructor
  · unfold gapCharge
    omega
  · intro h
    simp [gapCharge, h, gapRuns_zero t h false]

 theorem capacities (q : Word) (m : ℕ) :
    goodCapacity q m ≤ countBase true q ∧ goodCapacity q m ≤ m ∧
    badCapacity q m ≤ countBase false q ∧
    goodCapacity q m + badCapacity q m = min (countBase true q + countBase false q) m := by
  simp only [goodCapacity, badCapacity]
  omega

 theorem erased_valid (q : Word) (m : ℕ) : Valid q m (erasedTrace q m) := by
  rcases capacities q m with ⟨ha, hm, hb, ht⟩
  rcases select_counts q (goodCapacity q m) 0 with ⟨hka,hkb,hg,hr⟩
  constructor
  · exact select_query q _ _
  · simp only [erasedTrace, span]
    rw [hka, hkb, hg]
    simpa [Nat.min_eq_left ha] using hm

 theorem full_valid (q : Word) (m : ℕ) : Valid q m (fullTrace q m) := by
  rcases capacities q m with ⟨ha, hm, hb, ht⟩
  rcases select_counts q (goodCapacity q m) (badCapacity q m) with ⟨hka,hkb,hg,hr⟩
  constructor
  · exact select_query q _ _
  · simp only [fullTrace, span]
    rw [hka, hkb, hg, Nat.min_eq_left ha, Nat.min_eq_left hb]
    omega

 theorem valid_bounds {q : Word} {m : ℕ} {t : Trace} (ht : Valid q m t) :
    kept true t ≤ goodCapacity q m ∧
    kept true t + kept false t ≤ goodCapacity q m + badCapacity q m ∧
    countBase true q = kept true t + discarded true t ∧
    countBase false q = kept false t + discarded false t := by
  have ha := count_query true t
  have hb := count_query false t
  rw [ht.1] at ha hb
  have hs := ht.2
  unfold span at hs
  have hc := (capacities q m).2.2.2
  unfold goodCapacity at *
  omega

 theorem erased_counts (q : Word) (m : ℕ) :
    kept true (erasedTrace q m) = goodCapacity q m ∧
    kept false (erasedTrace q m) = 0 ∧ gapCharge (erasedTrace q m) = 0 := by
  rcases select_counts q (goodCapacity q m) 0 with ⟨ha,hb,hg,hr⟩
  have hk := (capacities q m).1
  simp only [erasedTrace]
  rw [ha, hb]
  simp [Nat.min_eq_left hk, gapCharge, hg, hr]

 theorem full_counts (q : Word) (m : ℕ) :
    kept true (fullTrace q m) = goodCapacity q m ∧
    kept false (fullTrace q m) = badCapacity q m ∧ gapCharge (fullTrace q m) = 0 := by
  rcases select_counts q (goodCapacity q m) (badCapacity q m) with ⟨ha,hb,hg,hr⟩
  have hk := (capacities q m).1
  have hl := (capacities q m).2.2.1
  simp only [fullTrace]
  rw [ha, hb]
  simp [Nat.min_eq_left hk, Nat.min_eq_left hl, gapCharge, hg, hr]

/-- Exact excess above the all-mismatch-erasing witness. -/
 theorem erase_excess {q : Word} {m : ℕ} {t : Trace}
    (ht : Valid q m t) (δ «λ» : ℝ) :
    cost δ «λ» t - cost δ «λ» (erasedTrace q m) =
      «λ» * ((goodCapacity q m : ℝ) - kept true t) +
      (δ - «λ») * kept false t + gapCharge t := by
  rcases valid_bounds ht with ⟨_,_,ha,hb⟩
  have he := erased_valid q m
  rcases valid_bounds he with ⟨_,_,hea,heb⟩
  rcases erased_counts q m with ⟨hka,hkb,hg⟩
  have ha' : (countBase true q : ℝ) = kept true t + discarded true t := by exact_mod_cast ha
  have hb' : (countBase false q : ℝ) = kept false t + discarded false t := by exact_mod_cast hb
  have hea' : (countBase true q : ℝ) = kept true (erasedTrace q m) + discarded true (erasedTrace q m) := by exact_mod_cast hea
  have heb' : (countBase false q : ℝ) = kept false (erasedTrace q m) + discarded false (erasedTrace q m) := by exact_mod_cast heb
  rw [hka] at hea'
  rw [hkb] at heb'
  simp only [cost, Nat.cast_add, hka, hkb, hg, Nat.cast_zero]
  linear_combination «λ» * hea' + «λ» * heb' - «λ» * ha' - «λ» * hb'

/-- Exact excess when mismatches are cheaper than discarding them. -/
 theorem full_excess {q : Word} {m : ℕ} {t : Trace}
    (ht : Valid q m t) (δ «λ» : ℝ) :
    cost δ «λ» t - cost δ «λ» (fullTrace q m) =
      δ * ((goodCapacity q m : ℝ) - kept true t) +
      («λ» - δ) * ((goodCapacity q m : ℝ) + badCapacity q m -
        (kept true t + kept false t)) + gapCharge t := by
  rcases valid_bounds ht with ⟨_,_,ha,hb⟩
  rcases valid_bounds (full_valid q m) with ⟨_,_,hfa,hfb⟩
  rcases full_counts q m with ⟨hka,hkb,hg⟩
  have ha' : (countBase true q : ℝ) = kept true t + discarded true t := by exact_mod_cast ha
  have hb' : (countBase false q : ℝ) = kept false t + discarded false t := by exact_mod_cast hb
  have hfa' : (countBase true q : ℝ) = kept true (fullTrace q m) + discarded true (fullTrace q m) := by exact_mod_cast hfa
  have hfb' : (countBase false q : ℝ) = kept false (fullTrace q m) + discarded false (fullTrace q m) := by exact_mod_cast hfb
  rw [hka] at hfa'
  rw [hkb] at hfb'
  simp only [cost, Nat.cast_add, hka, hkb, hg, Nat.cast_zero]
  linear_combination «λ» * hfa' + «λ» * hfb' - «λ» * ha' - «λ» * hb'

 theorem erased_optimal {q : Word} {m : ℕ} {δ «λ» : ℝ}
    («hλ» : 0 ≤ «λ») (hδ : «λ» ≤ δ) : PrimaryOptimal q m δ «λ» (erasedTrace q m) := by
  refine ⟨erased_valid q m, ?_⟩
  intro t ht
  have hk : (kept true t : ℝ) ≤ goodCapacity q m := by exact_mod_cast (valid_bounds ht).1
  have h1 := mul_nonneg «hλ» (sub_nonneg.mpr hk)
  have h2 := mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg (kept false t))
  have hg : (0 : ℝ) ≤ gapCharge t := Nat.cast_nonneg _
  have he := erase_excess ht δ «λ»
  linarith

 theorem full_optimal {q : Word} {m : ℕ} {δ «λ» : ℝ}
    (hδ : 0 ≤ δ) («hλ» : δ ≤ «λ») : PrimaryOptimal q m δ «λ» (fullTrace q m) := by
  refine ⟨full_valid q m, ?_⟩
  intro t ht
  have hk : (kept true t : ℝ) ≤ goodCapacity q m := by exact_mod_cast (valid_bounds ht).1
  have hsum : (kept true t : ℝ) + kept false t ≤ goodCapacity q m + badCapacity q m := by
    exact_mod_cast (valid_bounds ht).2.1
  have h1 := mul_nonneg hδ (sub_nonneg.mpr hk)
  have h2 := mul_nonneg (sub_nonneg.mpr «hλ») (sub_nonneg.mpr hsum)
  have hg : (0 : ℝ) ≤ gapCharge t := Nat.cast_nonneg _
  have he := full_excess ht δ «λ»
  linarith

 theorem tied_primary_iff {q : Word} {m : ℕ} {t : Trace} {«λ» : ℝ}
    («hλ» : 0 < «λ») (ht : Valid q m t) :
    PrimaryOptimal q m «λ» «λ» t ↔
      kept true t = goodCapacity q m ∧ gapCharge t = 0 := by
  have hk : (kept true t : ℝ) ≤ goodCapacity q m := by exact_mod_cast (valid_bounds ht).1
  have hg : (0 : ℝ) ≤ gapCharge t := Nat.cast_nonneg _
  have he := erase_excess ht «λ» «λ»
  have hopt := erased_optimal (q := q) (m := m) (le_of_lt «hλ») (le_refl «λ»)
  constructor
  · intro h
    have hle := h.2 _ (erased_valid q m)
    have hnonneg := mul_nonneg (le_of_lt «hλ») (sub_nonneg.mpr hk)
    have hk' : (kept true t : ℝ) = goodCapacity q m := by nlinarith
    have hg' : (gapCharge t : ℝ) = 0 := by nlinarith
    exact ⟨by exact_mod_cast hk', by exact_mod_cast hg'⟩
  · rintro ⟨hk',hg'⟩
    have heq : cost «λ» «λ» t = cost «λ» «λ» (erasedTrace q m) := by
      rw [hk',hg'] at he
      simp at he
      linarith
    refine ⟨ht, ?_⟩
    intro u hu
    rw [heq]
    exact hopt.2 u hu

 theorem expensive_mismatch_iff {q : Word} {m : ℕ} {t : Trace} {δ «λ» : ℝ}
    («hλ» : 0 < «λ») (hδ : «λ» < δ) (ht : Valid q m t) :
    PrimaryOptimal q m δ «λ» t ↔
      kept true t = goodCapacity q m ∧ kept false t = 0 ∧ gapCharge t = 0 := by
  have hk : (kept true t : ℝ) ≤ goodCapacity q m := by exact_mod_cast (valid_bounds ht).1
  have hb : (0 : ℝ) ≤ kept false t := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ gapCharge t := Nat.cast_nonneg _
  have he := erase_excess ht δ «λ»
  have hopt := erased_optimal (q := q) (m := m) (le_of_lt «hλ») (le_of_lt hδ)
  constructor
  · intro h
    have hle := h.2 _ (erased_valid q m)
    have h1 := mul_nonneg (le_of_lt «hλ») (sub_nonneg.mpr hk)
    have h2 := mul_nonneg (le_of_lt (sub_pos.mpr hδ)) hb
    have hk' : (kept true t : ℝ) = goodCapacity q m := by nlinarith
    have hb' : (kept false t : ℝ) = 0 := by nlinarith
    have hg' : (gapCharge t : ℝ) = 0 := by nlinarith
    exact ⟨by exact_mod_cast hk', by exact_mod_cast hb', by exact_mod_cast hg'⟩
  · rintro ⟨hk',hb',hg'⟩
    have heq : cost δ «λ» t = cost δ «λ» (erasedTrace q m) := by
      rw [hk',hb',hg'] at he
      simp at he
      linarith
    refine ⟨ht, ?_⟩
    intro u hu
    rw [heq]
    exact hopt.2 u hu

 theorem cheap_mismatch_iff {q : Word} {m : ℕ} {t : Trace} {δ «λ» : ℝ}
    (hδ : 0 < δ) («hλ» : δ < «λ») (ht : Valid q m t) :
    PrimaryOptimal q m δ «λ» t ↔
      kept true t = goodCapacity q m ∧ kept false t = badCapacity q m ∧ gapCharge t = 0 := by
  have hk : (kept true t : ℝ) ≤ goodCapacity q m := by exact_mod_cast (valid_bounds ht).1
  have hs : (kept true t : ℝ) + kept false t ≤ goodCapacity q m + badCapacity q m := by
    exact_mod_cast (valid_bounds ht).2.1
  have hg : (0 : ℝ) ≤ gapCharge t := Nat.cast_nonneg _
  have he := full_excess ht δ «λ»
  have hopt := full_optimal (q := q) (m := m) (le_of_lt hδ) (le_of_lt «hλ»)
  constructor
  · intro h
    have hle := h.2 _ (full_valid q m)
    have h1 := mul_nonneg (le_of_lt hδ) (sub_nonneg.mpr hk)
    have h2 := mul_nonneg (le_of_lt (sub_pos.mpr «hλ»)) (sub_nonneg.mpr hs)
    have hk' : (kept true t : ℝ) = goodCapacity q m := by nlinarith
    have hs' : (kept true t : ℝ) + kept false t = goodCapacity q m + badCapacity q m := by nlinarith
    have hb' : (kept false t : ℝ) = badCapacity q m := by linarith
    have hg' : (gapCharge t : ℝ) = 0 := by nlinarith
    exact ⟨by exact_mod_cast hk', by exact_mod_cast hb', by exact_mod_cast hg'⟩
  · rintro ⟨hk',hb',hg'⟩
    have heq : cost δ «λ» t = cost δ «λ» (fullTrace q m) := by
      rw [hk',hb',hg'] at he
      simp at he
      linarith
    refine ⟨ht, ?_⟩
    intro u hu
    rw [heq]
    exact hopt.2 u hu

 theorem every_tied_retention (q : Word) (m j : ℕ) {«λ» : ℝ} («hλ» : 0 < «λ»)
    (hj : j ≤ badCapacity q m) :
    ∃ t, PrimaryOptimal q m «λ» «λ» t ∧ kept false t = j := by
  let t := select q (goodCapacity q m) j
  rcases select_counts q (goodCapacity q m) j with ⟨ha,hb,hg,hr⟩
  have hk := (capacities q m).1
  have hjb : j ≤ countBase false q := le_trans hj (capacities q m).2.2.1
  have hsum : goodCapacity q m + j ≤ m := by
    have h := (capacities q m).2.2.2
    omega
  have hka : kept true t = goodCapacity q m := by simpa [t, Nat.min_eq_left hk] using ha
  have hkb : kept false t = j := by simpa [t, Nat.min_eq_left hjb] using hb
  have hgc : gapCharge t = 0 := by simp [t, gapCharge, hg, hr]
  have ht : Valid q m t := by
    constructor
    · exact select_query q _ _
    · simpa [span, hka, hkb, t, hg] using hsum
  exact ⟨t, (tied_primary_iff «hλ» ht).2 ⟨hka,hgc⟩,hkb⟩

 theorem zero_kept_bad_iff_likelihood_best {q : Word} {m : ℕ} {t : Trace}
    {«λ» pA pC : ℝ} («hλ» : 0 < «λ») (hA : 0 < pA) (hC0 : 0 ≤ pC) (hC1 : pC < 1)
    (ht : PrimaryOptimal q m «λ» «λ» t) :
    (∀ u, PrimaryOptimal q m «λ» «λ» u → retainedLikelihood pA pC u ≤ retainedLikelihood pA pC t)
      ↔ kept false t = 0 := by
  have hkt := ((tied_primary_iff «hλ» ht.1).1 ht).1
  have hpos : 0 < pA ^ goodCapacity q m := pow_pos hA _
  have pow_le : ∀ j : ℕ, pC ^ j ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      calc
        pC ^ j * pC ≤ 1 * pC := mul_le_mul_of_nonneg_right ih hC0
        _ ≤ 1 := by linarith
  have pow_lt : ∀ j : ℕ, 0 < j → pC ^ j < 1 := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ]
    calc
      pC ^ k * pC ≤ 1 * pC := mul_le_mul_of_nonneg_right (pow_le k) hC0
      _ < 1 := by simpa using hC1
  constructor
  · intro h
    by_contra hn
    have he := erased_optimal (q := q) (m := m) (le_of_lt «hλ») (le_refl «λ»)
    have hle := h _ he
    rcases erased_counts q m with ⟨hka,hkb,_⟩
    have hsmall := pow_lt (kept false t) (by omega)
    simp only [retainedLikelihood, hka, hkb, pow_zero, mul_one, hkt] at hle
    nlinarith
  · intro hb u hu
    have hku := ((tied_primary_iff «hλ» hu.1).1 hu).1
    simp only [retainedLikelihood, hkt, hku, hb, pow_zero, mul_one]
    exact mul_le_of_le_one_right (le_of_lt hpos) (pow_le _)

 theorem global_erasure {Θ : Type*} {q : Word} {m : ℕ} {t : Trace}
    {«λ» : ℝ} (pA pC : Θ → ℝ) («hλ» : 0 < «λ»)
    (hA : ∀ θ, 0 < pA θ) (hC0 : ∀ θ, 0 ≤ pC θ) (hC1 : ∀ θ, pC θ < 1)
    (θ : Θ) (ht : PrimaryOptimal q m «λ» «λ» t)
    (hbest : ∀ u θ', PrimaryOptimal q m «λ» «λ» u →
      retainedLikelihood (pA θ') (pC θ') u ≤ retainedLikelihood (pA θ) (pC θ) t) :
    kept false t = 0 := by
  apply (zero_kept_bad_iff_likelihood_best «hλ» (hA θ) (hC0 θ) (hC1 θ) ht).1
  intro u hu
  exact hbest u θ hu

 theorem full_likelihood_tied_formula {q : Word} {m : ℕ} {t : Trace}
    {«λ» pA pC nullA nullC : ℝ} («hλ» : 0 < «λ») (ht : PrimaryOptimal q m «λ» «λ» t) :
    fullLikelihood pA pC nullA nullC t =
      pA ^ goodCapacity q m * pC ^ kept false t *
      nullA ^ (countBase true q - goodCapacity q m) *
      nullC ^ (countBase false q - kept false t) := by
  have hk := ((tied_primary_iff «hλ» ht.1).1 ht).1
  rcases valid_bounds ht.1 with ⟨_,_,ha,hb⟩
  have hda : discarded true t = countBase true q - goodCapacity q m := by omega
  have hdb : discarded false t = countBase false q - kept false t := by omega
  simp [fullLikelihood, retainedLikelihood, hk, hda, hdb]

 theorem null_factorization (a b k j : ℕ) (hk : k ≤ a) (hj : j ≤ b)
    (pA pC nullA nullC : ℝ) (hA : nullA ≠ 0) (hC : nullC ≠ 0) :
    pA^k * pC^j * nullA^(a-k) * nullC^(b-j) =
      nullA^a * nullC^b * (pA/nullA)^k * (pC/nullC)^j := by
  have hpowA : nullA^a = nullA^k * nullA^(a-k) := by
    rw [← pow_add]
    congr 1
    omega
  have hpowC : nullC^b = nullC^j * nullC^(b-j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpowA, hpowC, div_pow, div_pow]
  field_simp [hA, hC]
  <;> ring

 theorem full_likelihood_neutral {q : Word} {m : ℕ} {t u : Trace}
    {«λ» pA pC nullA : ℝ} («hλ» : 0 < «λ»)
    (ht : PrimaryOptimal q m «λ» «λ» t) (hu : PrimaryOptimal q m «λ» «λ» u) :
    fullLikelihood pA pC nullA pC t = fullLikelihood pA pC nullA pC u := by
  rw [full_likelihood_tied_formula «hλ» ht, full_likelihood_tied_formula «hλ» hu]
  have htC := (valid_bounds ht.1).2.2.2
  have huC := (valid_bounds hu.1).2.2.2
  have hpT : pC ^ kept false t * pC ^ (countBase false q - kept false t) = pC ^ countBase false q := by
    rw [← pow_add]
    congr 1
    omega
  have hpU : pC ^ kept false u * pC ^ (countBase false q - kept false u) = pC ^ countBase false q := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ = (pA ^ goodCapacity q m * nullA ^ (countBase true q - goodCapacity q m)) *
        (pC ^ kept false t * pC ^ (countBase false q - kept false t)) := by ring
    _ = (pA ^ goodCapacity q m * nullA ^ (countBase true q - goodCapacity q m)) *
        (pC ^ kept false u * pC ^ (countBase false q - kept false u)) := by rw [hpT, hpU]
    _ = _ := by ring

 theorem jcStep_valid {x : ℝ} {v : Message} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hv : MessageValid v) : MessageValid (jcStep x v) := by
  rcases hv with ⟨ha,hb,hba⟩
  have h1 : 0 ≤ (1-x)*v.2 := mul_nonneg (by linarith) hb
  have h2 : 0 < (1+3*x)*v.1 := mul_pos (by linarith) ha
  have h3 : 0 ≤ (1-x)*v.1 := mul_nonneg (by linarith) (le_of_lt ha)
  have h4 : 0 ≤ (3+x)*v.2 := mul_nonneg (by linarith) hb
  have hd : 0 ≤ x*(v.1-v.2) := mul_nonneg hx (by linarith)
  unfold MessageValid jcStep
  dsimp
  constructor
  · nlinarith
  constructor <;> nlinarith

 theorem join_valid {u v : Message} (hu : MessageValid u) (hv : MessageValid v) :
    MessageValid (joinMsg u v) := by
  rcases hu with ⟨hua,hub,huab⟩
  rcases hv with ⟨hva,hvb,hvab⟩
  refine ⟨mul_pos hua hva, mul_nonneg hub hvb, ?_⟩
  exact mul_le_mul huab hvab hvb (le_of_lt hua)

 theorem message_valid (e : JCExpr) : MessageValid (message e) := by
  induction e with
  | leaf => norm_num [message, MessageValid]
  | edge x h0 h1 e ih => exact jcStep_valid h0 h1 ih
  | join u v ihu ihv => exact join_valid ihu ihv

 theorem jc_probability_bounds (e : JCExpr) :
    0 < probA (message e) ∧ 0 ≤ probC (message e) ∧ probC (message e) ≤ 1/4 := by
  rcases message_valid e with ⟨ha,hb,hba⟩
  have hden : 0 < (message e).1 + 3*(message e).2 := by linarith
  refine ⟨div_pos ha hden, div_nonneg hb (le_of_lt hden), ?_⟩
  unfold probC
  apply (div_le_iff₀ hden).2
  linarith

 theorem jc_likelihood_bound (e : JCExpr) (k j : ℕ) :
    probA (message e)^k * probC (message e)^j ≤ probA (message e)^k * (1/4)^j := by
  rcases jc_probability_bounds e with ⟨hA,hC,hC4⟩
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (pow_pos hA _))
  gcongr

 theorem jc_zero_edge_parameter (e : JCExpr) :
    probA (jcStep 0 (message e)) = 1/4 ∧ probC (jcStep 0 (message e)) = 1/4 := by
  rcases message_valid e with ⟨ha,hb,_⟩
  have ht : 0 < ((message e).1 + 3*(message e).2) / 4 := by linarith
  have hz : jcStep 0 (message e) =
      (((message e).1 + 3*(message e).2) / 4,
       ((message e).1 + 3*(message e).2) / 4) := by
    ext <;> dsimp [jcStep] <;> ring
  rw [hz]
  unfold probA probC
  dsimp
  have hd : ((message e).1 + 3*(message e).2) / 4 +
      3 * (((message e).1 + 3*(message e).2) / 4) ≠ 0 := by linarith
  constructor <;> apply (div_eq_iff hd).2 <;> ring

end PaparaErasureChallenge
