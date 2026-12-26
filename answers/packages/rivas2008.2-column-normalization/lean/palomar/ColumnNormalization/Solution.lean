module

public import Mathlib

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalizationChallenge

/- Source module: Defs. -/
section Defs

def wordWeight {α : Type*} (w : α → ℝ) (xs : List α) : ℝ :=
  (xs.map w).prod

def wordLaw {α : Type*} (C : ℝ) (w : α → ℝ) (xs : List α) : ℝ :=
  C * wordWeight w xs

def columnMass {α : Type*} [Fintype α] (w : α → ℝ) : ℝ := ∑ a, w a

def augmentedWeight {α : Type*} (g : ℝ) (v : α → ℝ) : Option α → ℝ
  | none => g
  | some a => v a

def eraseHidden {α : Type*} (xs : List (Option α)) : List α :=
  xs.filterMap id

/-- Exactly one natural-number gap run before every visible column and after the last. -/
def GapRuns {α : Type*} : List α → Type
  | [] => ℕ
  | _ :: xs => ℕ × GapRuns xs

def inflate {α : Type*} : (xs : List α) → GapRuns xs → List (Option α)
  | [], n => List.replicate n none
  | a :: xs, (n, r) => List.replicate n none ++ some a :: inflate xs r

def addHidden {α : Type*} : (xs : List α) → GapRuns xs → GapRuns xs
  | [], n => (show ℕ from n) + 1
  | _ :: _, (n, r) => (n + 1, r)

def runWeight {α : Type*} (g : ℝ) : (xs : List α) → GapRuns xs → ℝ
  | [], n => g ^ (show ℕ from n)
  | _ :: xs, (n, r) => g ^ n * runWeight g xs r

/-- The actual erasure fibre, including all positions of all invisible columns. -/
def ErasureFiber {α : Type*} (xs : List α) :=
  {h : List (Option α) // eraseHidden h = xs}

def erasedMass {α : Type*} (C g : ℝ) (v : α → ℝ) (xs : List α) : ℝ :=
  ∑' h : ErasureFiber xs, wordLaw C (augmentedWeight g v) h.val

/-- Literal single-denominator expression in Rivas--Eddy (2008), equation (29). -/
def singleFactorMass {α : Type*} (C g : ℝ) (v : α → ℝ) (xs : List α) : ℝ :=
  C / (1 - g) * wordWeight v xs

/-- Positive damping works for every finite nonnegative column-weight vector. -/
def canonicalActivity (T : ℝ) : ℝ := 1 / (1 + T)

/-- Three possible visible homology columns for a unary alphabet on two leaves. -/
inductive DeletionColumn
  | leftOnly | rightOnly | both
  deriving DecidableEq

instance : Fintype DeletionColumn :=
  Fintype.ofList [.leftOnly, .rightOnly, .both] (by
    intro column
    cases column <;> simp)

def deletionPattern : Bool × Bool → Option DeletionColumn
  | (false, false) => none
  | (true, false) => some .leftOnly
  | (false, true) => some .rightOnly
  | (true, true) => some .both

def survivalWeight (d : ℝ) : Bool → ℝ
  | false => d
  | true => 1 - d

def deletionSite (d₁ d₂ : ℝ) : Option DeletionColumn → ℝ
  | none => d₁ * d₂
  | some .leftOnly => (1 - d₁) * d₂
  | some .rightOnly => d₁ * (1 - d₂)
  | some .both => (1 - d₁) * (1 - d₂)

def shortDeletionHistories : Finset (List (Option DeletionColumn)) :=
  { [some .both], [none, some .both], [some .both, none],
    [none, none, some .both], [none, some .both, none], [some .both, none, none] }

def residueObservation {α : Type*} (d : ℝ) (P : α → α → ℝ) (i : α) : Option α → ℝ
  | none => d
  | some j => (1 - d) * P i j

def labelledDeletionSite {α : Type*} [Fintype α] (pi : α → ℝ)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ) (u : Option α × Option α) : ℝ :=
  ∑ i, pi i * (residueObservation d₁ P₁ i u.1 * residueObservation d₂ P₂ i u.2)

def deletionMask {α : Type*} (u : Option α × Option α) : Bool × Bool :=
  (u.1.isSome, u.2.isSome)

def labelledMaskWeight {α : Type*} [Fintype α] (pi : α → ℝ)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ) (m : Bool × Bool) : ℝ :=
  ∑ u : Option α × Option α,
    if deletionMask u = m then labelledDeletionSite pi d₁ d₂ P₁ P₂ u else 0

end Defs

/- Source module: WordLaw. -/
section WordLaw

variable {α β : Type*}

@[simp] theorem wordWeight_nil (w : α → ℝ) : wordWeight w [] = 1 := rfl

@[simp] theorem wordWeight_cons (w : α → ℝ) (a : α) (xs : List α) :
    wordWeight w (a :: xs) = w a * wordWeight w xs := rfl

theorem wordWeight_append (w : α → ℝ) (xs ys : List α) :
    wordWeight w (xs ++ ys) = wordWeight w xs * wordWeight w ys := by
  simp [wordWeight, List.map_append, List.prod_append]

theorem wordWeight_nonneg (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (xs : List α) :
    0 ≤ wordWeight w xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact mul_nonneg (hw a) ih

theorem wordWeight_scale (c : ℝ) (w : α → ℝ) (xs : List α) :
    wordWeight (fun a => c * w a) xs = c ^ xs.length * wordWeight w xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [wordWeight_cons, List.length_cons, ih, pow_succ]; ring

/-- The fixed-length sum is over actual ordered words, not a supplied mass certificate. -/
theorem word_sum_length [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    (∑ x : Fin n → α, wordLaw C w (List.ofFn x)) = C * columnMass w ^ n := by
  simp only [wordLaw, wordWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [← Finset.mul_sum, ← Fintype.sum_pow]
  rfl

theorem word_length_hasSum [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    HasSum (fun x : Fin n → α => wordLaw C w (List.ofFn x))
      (C * columnMass w ^ n) := by
  simpa only [word_sum_length] using
    (hasSum_fintype (fun x : Fin n → α => wordLaw C w (List.ofFn x)))

/-- Absolute convergence and total mass for every finite nonnegative column alphabet. -/
theorem word_law_hasSum [Fintype α] (C : ℝ) (hC : 0 ≤ C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hT : columnMass w < 1) :
    HasSum (wordLaw C w) (C / (1 - columnMass w)) := by
  have hT0 : 0 ≤ columnMass w := Finset.sum_nonneg (fun a _ => hw a)
  have hg : HasSum (fun n : ℕ => C * columnMass w ^ n)
      (C / (1 - columnMass w)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hT0 hT).mul_left C
  let f : (Σ n : ℕ, Fin n → α) → ℝ := fun z => wordLaw C w (List.ofFn z.2)
  have hnonneg (z : Σ n : ℕ, Fin n → α) : 0 ≤ f z :=
    mul_nonneg hC (wordWeight_nonneg w hw (List.ofFn z.2))
  have hslice (n : ℕ) :
      HasSum (fun x : Fin n → α => f ⟨n, x⟩) (C * columnMass w ^ n) :=
    word_length_hasSum C w n
  have hs : Summable f := by
    refine (summable_sigma_of_nonneg hnonneg).2 ⟨fun n => (hslice n).summable, ?_⟩
    simpa only [(hslice _).tsum_eq] using hg.summable
  have hh : HasSum f (C / (1 - columnMass w)) := hg.sigma_of_hasSum hslice hs
  exact (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mp hh

/-- Normalization has one possible constant; convergence is necessary, not assumed. -/
theorem word_law_normalized_iff [Fintype α] (C : ℝ) (hC : 0 < C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw C w) 1 ↔ columnMass w < 1 ∧ C = 1 - columnMass w := by
  constructor
  · intro h
    have hs : HasSum (fun z : Σ n : ℕ, Fin n → α =>
        wordLaw C w (List.ofFn z.2)) 1 :=
      (List.equivSigmaTuple (α := α)).symm.hasSum_iff.mpr h
    have hn := hs.sigma (word_length_hasSum C w)
    have hg : Summable (fun n : ℕ => columnMass w ^ n) :=
      (summable_mul_left_iff (ne_of_gt hC)).mp hn.summable
    have hT : columnMass w < 1 :=
      lt_of_le_of_lt (le_abs_self _) (summable_geometric_iff_norm_lt_one.mp hg)
    have hmass : C / (1 - columnMass w) = 1 :=
      (word_law_hasSum C hC.le w hw hT).unique h
    exact ⟨hT, (div_eq_one_iff_eq (ne_of_gt (sub_pos.mpr hT))).mp hmass⟩
  · rintro ⟨hT, rfl⟩
    simpa only [div_self (ne_of_gt (sub_pos.mpr hT))] using
      word_law_hasSum (1 - columnMass w) (sub_nonneg.mpr hT.le) w hw hT

theorem word_law_not_summable [Fintype α] (C : ℝ) (hC : C ≠ 0)
    (w : α → ℝ) (hT : 1 ≤ columnMass w) :
    ¬Summable (wordLaw C w) := by
  intro h
  have hs : Summable (fun z : Σ n : ℕ, Fin n → α =>
      wordLaw C w (List.ofFn z.2)) :=
    (List.equivSigmaTuple (α := α)).symm.summable_iff.mpr h
  have hn := hs.sigma' (fun n => (word_length_hasSum C w n).summable)
  have hg : Summable (fun n : ℕ => columnMass w ^ n) := by
    apply (summable_mul_left_iff hC).mp
    simpa only [(word_length_hasSum C w _).tsum_eq] using hn
  have ht := summable_geometric_iff_norm_lt_one.mp hg
  exact (not_lt_of_ge hT) (lt_of_le_of_lt (le_abs_self _) ht)

/-- A direct probability law for any finite nonnegative weight vector. This does not assert
that the columns arise from a continuous-time sequence process. -/
theorem activity_normalized [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw (canonicalActivity (columnMass w))
      (fun a => canonicalActivity (columnMass w) * w a)) 1 := by
  let T := columnMass w
  have hT : 0 ≤ T := Finset.sum_nonneg (fun a _ => hw a)
  have hd : 0 < 1 + T := by linarith
  have ha : 0 < canonicalActivity T := one_div_pos.mpr hd
  have hm : columnMass (fun a => canonicalActivity T * w a) =
      canonicalActivity T * T := by simp only [columnMass, ← Finset.mul_sum]; rfl
  apply (word_law_normalized_iff _ ha _ (fun a => mul_nonneg ha.le (hw a))).2
  rw [hm]
  constructor
  · dsimp [canonicalActivity]
    rw [one_div_mul_eq_div]
    apply (div_lt_one hd).mpr
    linarith
  · dsimp [canonicalActivity]
    field_simp [ne_of_gt hd]
    ring

/-- Product-series lemma used for genuinely independent, countably valued gap runs. -/
theorem product_hasSum_nonneg (f : α → ℝ) (g : β → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) {F G : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun x : α × β => f x.1 * g x.2) (F * G) := by
  apply hf.mul hg
  apply (summable_prod_of_nonneg (fun x => mul_nonneg (hf0 x.1) (hg0 x.2))).2
  refine ⟨fun a => hg.summable.mul_left (f a), ?_⟩
  simpa only [(hg.mul_left _).tsum_eq] using hf.summable.mul_right G

end WordLaw

/- Source module: Erasure. -/
section Erasure

variable {α : Type*}

@[simp] theorem eraseHidden_nil : eraseHidden ([] : List (Option α)) = [] := rfl

@[simp] theorem eraseHidden_none (xs : List (Option α)) :
    eraseHidden (none :: xs) = eraseHidden xs := rfl

@[simp] theorem eraseHidden_some (a : α) (xs : List (Option α)) :
    eraseHidden (some a :: xs) = a :: eraseHidden xs := rfl

theorem eraseHidden_inflate (xs : List α) (r : GapRuns xs) :
    eraseHidden (inflate xs r) = xs := by
  induction xs with
  | nil =>
      change (List.replicate r (@none α)).reduceOption = []
      exact List.reduceOption_replicate_none
  | cons a xs ih =>
      rcases r with ⟨n, r⟩
      change (List.replicate n none ++ some a :: inflate xs r).reduceOption = a :: xs
      rw [List.reduceOption_append, List.reduceOption_replicate_none,
        List.reduceOption_cons_of_some, List.nil_append]
      exact congrArg (List.cons a) (ih r)

/-- A first visible symbol uniquely separates its leading invisible run. -/
theorem run_prefix_injective (a : α) (n m : ℕ) (u v : List (Option α))
    (h : List.replicate n none ++ some a :: u =
      List.replicate m none ++ some a :: v) : n = m ∧ u = v := by
  induction n generalizing m with
  | zero =>
      cases m with
      | zero => simpa using h
      | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
      cases m with
      | zero => simp [List.replicate_succ] at h
      | succ m =>
          have hh : List.replicate n none ++ some a :: u =
              List.replicate m none ++ some a :: v := by
            simpa only [List.replicate_succ, List.cons_append,
              List.cons.injEq, true_and] using h
          obtain ⟨hn, huv⟩ := ih m hh
          exact ⟨congrArg Nat.succ hn, huv⟩

theorem inflate_injective (xs : List α) : Function.Injective (inflate xs) := by
  induction xs with
  | nil =>
      intro n m h
      change List.replicate n (none : Option α) = List.replicate m none at h
      exact List.length_replicate.symm.trans
        ((congrArg (@List.length (Option α)) h).trans List.length_replicate)
  | cons a xs ih =>
      rintro ⟨n, r⟩ ⟨m, s⟩ h
      obtain ⟨hnm, hrs⟩ := run_prefix_injective a n m _ _ h
      exact Prod.ext hnm (ih hrs)

/-- Every complete ordered history has its own unique sequence of gap runs. -/
theorem inflate_surjective_fiber (xs : List α) (h : List (Option α))
    (he : eraseHidden h = xs) : ∃ r : GapRuns xs, inflate xs r = h := by
  induction xs generalizing h with
  | nil =>
      have he' : h.reduceOption = [] := he
      obtain ⟨n, hn⟩ := (List.reduceOption_eq_nil_iff h).mp he'
      exact ⟨n, hn.symm⟩
  | cons a xs ih =>
      change h.filterMap id = a :: xs at he
      rw [List.filterMap_eq_cons_iff] at he
      obtain ⟨l₁, b, l₂, hh, hl₁, hb, hl₂⟩ := he
      have hb' : b = some a := hb
      have hp : l₁ = List.replicate l₁.length none :=
        List.eq_replicate_of_mem hl₁
      obtain ⟨r, hr⟩ := ih l₂ hl₂
      refine ⟨(l₁.length, r), ?_⟩
      simpa only [inflate, hr, ← hp, ← hb'] using hh.symm

def inflateEquiv (xs : List α) : GapRuns xs ≃ ErasureFiber xs :=
  Equiv.ofBijective (fun r => ⟨inflate xs r, eraseHidden_inflate xs r⟩)
    ⟨fun r s h => inflate_injective xs (congrArg Subtype.val h),
      fun h => by
        obtain ⟨r, hr⟩ := inflate_surjective_fiber xs h.val h.property
        exact ⟨r, Subtype.ext hr⟩⟩

theorem runWeight_nonneg (g : ℝ) (hg : 0 ≤ g) (xs : List α) (r : GapRuns xs) :
    0 ≤ runWeight g xs r := by
  induction xs with
  | nil => simpa only [runWeight] using pow_nonneg hg (r : ℕ)
  | cons a xs ih => exact mul_nonneg (pow_nonneg hg r.1) (ih r.2)

theorem wordWeight_replicate (w : α → ℝ) (n : ℕ) (a : α) :
    wordWeight w (List.replicate n a) = w a ^ n := by
  simp [wordWeight]

theorem wordWeight_inflate (g : ℝ) (v : α → ℝ) (xs : List α) (r : GapRuns xs) :
    wordWeight (augmentedWeight g v) (inflate xs r) =
      wordWeight v xs * runWeight g xs r := by
  induction xs with
  | nil => simpa [inflate, runWeight, augmentedWeight] using
      wordWeight_replicate (augmentedWeight g v) r none
  | cons a xs ih =>
      rcases r with ⟨n, r⟩
      simp only [inflate, wordWeight_append, wordWeight_replicate,
        wordWeight_cons, augmentedWeight, runWeight, ih r]
      ring

theorem gap_runs_hasSum (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (runWeight g xs) ((1 - g)⁻¹ ^ (xs.length + 1)) := by
  have hg := hasSum_geometric_of_lt_one hg0 hg1
  induction xs with
  | nil =>
      change HasSum (fun n : ℕ => g ^ n) ((1 - g)⁻¹ ^ (([] : List α).length + 1))
      simpa only [List.length_nil, Nat.zero_add, pow_one] using hg
  | cons a xs ih =>
      have hh := product_hasSum_nonneg (fun n : ℕ => g ^ n) (runWeight g xs)
        (pow_nonneg hg0) (runWeight_nonneg g hg0 xs) hg ih
      change HasSum (fun r : ℕ × GapRuns xs => g ^ r.1 * runWeight g xs r.2) _
      simpa only [List.length_cons, pow_succ, mul_comm] using hh

/-- Exact sum over the actual erasure fibre, for every length, including all hidden placements. -/
theorem erased_mass_hasSum (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (fun h : ErasureFiber xs => wordLaw C (augmentedWeight g v) h.val)
      (C / (1 - g) ^ (xs.length + 1) * wordWeight v xs) := by
  have hh := (gap_runs_hasSum g hg0 hg1 xs).mul_left (C * wordWeight v xs)
  have hh' : HasSum (fun r : GapRuns xs =>
      wordLaw C (augmentedWeight g v) (inflate xs r))
      (C / (1 - g) ^ (xs.length + 1) * wordWeight v xs) := by
    simpa only [wordLaw, wordWeight_inflate, mul_assoc, div_eq_mul_inv,
      inv_pow, mul_left_comm, mul_comm] using hh
  exact (inflateEquiv xs).hasSum_iff.mp hh'

theorem erased_mass_formula (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    erasedMass C g v xs = C / (1 - g) ^ (xs.length + 1) * wordWeight v xs :=
  (erased_mass_hasSum C g v hg0 hg1 xs).tsum_eq

theorem erased_mass_as_word_law (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    erasedMass C g v = wordLaw (C / (1 - g)) (fun a => v a / (1 - g)) := by
  funext xs
  rw [erased_mass_formula C g v hg0 hg1 xs]
  simp only [wordLaw, div_eq_mul_inv]
  have hs := wordWeight_scale ((1 - g)⁻¹) v xs
  rw [show (fun a => v a * (1 - g)⁻¹) =
      (fun a => (1 - g)⁻¹ * v a) by funext a; ring, hs]
  rw [pow_succ, mul_inv_rev, ← inv_pow]
  ring

/-- Erasing invisible columns preserves normalization, with the length-dependent correction. -/
theorem erased_mass_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (erasedMass (1 - g - columnMass v) g v) 1 := by
  have hS : 0 ≤ columnMass v := Finset.sum_nonneg (fun a _ => hv a)
  have hg1 : g < 1 := by linarith
  have hd : 0 < 1 - g := sub_pos.mpr hg1
  rw [erased_mass_as_word_law _ g v hg0 hg1]
  have hm : columnMass (fun a => v a / (1 - g)) = columnMass v / (1 - g) := by
    simp only [columnMass, Finset.sum_div]
  apply (word_law_normalized_iff _ (div_pos (by linarith) hd) _
    (fun a => div_nonneg (hv a) hd.le)).2
  rw [hm]
  constructor
  · exact (div_lt_one hd).mpr (by linarith)
  · field_simp [ne_of_gt hd]

/-- Complete normalized repair for arbitrary finite nonnegative raw weights. -/
theorem activity_erased_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) :
    HasSum (erasedMass (canonicalActivity (g + columnMass v))
      (canonicalActivity (g + columnMass v) * g)
      (fun a => canonicalActivity (g + columnMass v) * v a)) 1 := by
  let S := columnMass v
  let a := canonicalActivity (g + S)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun x _ => hv x)
  have hd : 0 < 1 + (g + S) := by linarith
  have ha : 0 < a := one_div_pos.mpr hd
  have hm : columnMass (fun x => a * v x) = a * S := by
    simp only [columnMass, ← Finset.mul_sum]
    rfl
  have he : a + a * g + a * S = 1 := by
    dsimp [a, canonicalActivity]
    field_simp [ne_of_gt hd]
    ring
  have ht : a * g + columnMass (fun x => a * v x) < 1 := by rw [hm]; linarith
  have hc : 1 - a * g - columnMass (fun x => a * v x) = a := by rw [hm]; linarith
  have hh := erased_mass_normalized (a * g) (fun x => a * v x)
    (mul_nonneg ha.le hg) (fun x => mul_nonneg ha.le (hv x)) ht
  simpa only [hc] using hh

/-- Total mass left by using only one hidden-column denominator. -/
theorem single_factor_total_mass [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (singleFactorMass (1 - g - columnMass v) g v)
      (1 - g * columnMass v / ((1 - g) * (1 - columnMass v))) := by
  have hS0 : 0 ≤ columnMass v := Finset.sum_nonneg (fun a _ => hv a)
  have hg1 : g < 1 := by linarith
  have hS1 : columnMass v < 1 := by linarith
  have hd : 0 < 1 - g := sub_pos.mpr hg1
  have hc : 0 ≤ (1 - g - columnMass v) / (1 - g) :=
    div_nonneg (by linarith) hd.le
  have hh := word_law_hasSum _ hc v hv hS1
  change HasSum (wordLaw ((1 - g - columnMass v) / (1 - g)) v) _
  convert hh using 1
  field_simp [ne_of_gt hd, ne_of_gt (sub_pos.mpr hS1)]
  ring

theorem single_factor_mass_lt_one [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 < g) (hv : ∀ a, 0 ≤ v a) (hS : 0 < columnMass v)
    (hT : g + columnMass v < 1) :
    (∑' xs, singleFactorMass (1 - g - columnMass v) g v xs) < 1 := by
  rw [(single_factor_total_mass g v hg.le hv hT).tsum_eq]
  have hdg : 0 < 1 - g := by linarith
  have hds : 0 < 1 - columnMass v := by linarith
  have hp := div_pos (mul_pos hg hS) (mul_pos hdg hds)
  linarith

/-- The single-denominator marginal is correct at all lengths only in the two degenerate cases. -/
theorem single_factor_correct_iff [Fintype α] (C g : ℝ) (hC : 0 < C)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (v : α → ℝ) (_hv : ∀ a, 0 ≤ v a) :
    (∀ xs, erasedMass C g v xs = singleFactorMass C g v xs) ↔
      g = 0 ∨ ∀ a, v a = 0 := by
  constructor
  · intro h
    by_cases hg : g = 0
    · exact Or.inl hg
    · right
      intro a
      have ha := h [a]
      rw [erased_mass_formula C g v hg0 hg1] at ha
      simp only [singleFactorMass, wordWeight_cons, wordWeight_nil,
        mul_one, List.length_singleton] at ha
      have hd : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hg1)
      have heq : C * v a * g = 0 := by
        have he : C * v a / (1 - g) ^ 2 = C * v a / (1 - g) := by
          simpa only [Nat.reduceAdd, mul_div_right_comm] using ha
        have hm : C * v a = C * v a * (1 - g) := by
          apply (div_eq_div_iff (pow_ne_zero _ hd) hd).mp at he
          rw [pow_two] at he
          apply (mul_right_cancel₀ hd)
          linear_combination he
        linear_combination hm
      rcases mul_eq_zero.mp heq with hCv | hgz
      · exact (mul_eq_zero.mp hCv).resolve_left (ne_of_gt hC)
      · exact (hg hgz).elim
  · rintro (rfl | hz) xs
    · simp [erased_mass_formula C 0 v (by norm_num) (by norm_num), singleFactorMass]
    · cases xs with
      | nil => simp [erased_mass_formula C g v hg0 hg1, singleFactorMass]
      | cons a xs => simp [erased_mass_formula C g v hg0 hg1, singleFactorMass, hz]

end Erasure

/- Source module: Deletion. -/
section Deletion

theorem deletionPattern_bijective : Function.Bijective deletionPattern := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [deletionPattern]
  · intro u
    cases u with
    | none => exact ⟨(false, false), rfl⟩
    | some u => cases u with
      | leftOnly => exact ⟨(true, false), rfl⟩
      | rightOnly => exact ⟨(false, true), rfl⟩
      | both => exact ⟨(true, true), rfl⟩

/-- The column law is exactly the pushforward of two independent deletion coins. -/
theorem deletion_site_independent (d₁ d₂ : ℝ) (x : Bool × Bool) :
    deletionSite d₁ d₂ (deletionPattern x) =
      survivalWeight d₁ x.1 * survivalWeight d₂ x.2 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem deletion_site_nonneg (d₁ d₂ : ℝ)
    (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1)
    (u : Option DeletionColumn) : 0 ≤ deletionSite d₁ d₂ u := by
  cases u with
  | none => exact mul_nonneg h₁.1 h₂.1
  | some u => cases u with
    | leftOnly => exact mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1
    | rightOnly => exact mul_nonneg h₁.1 (sub_nonneg.mpr h₂.2)
    | both => exact mul_nonneg (sub_nonneg.mpr h₁.2) (sub_nonneg.mpr h₂.2)

theorem deletion_site_normalized (d₁ d₂ : ℝ) : columnMass (deletionSite d₁ d₂) = 1 := by
  unfold columnMass
  rw [← deletionPattern_bijective.sum_comp (deletionSite d₁ d₂)]
  simp only [deletion_site_independent, Fintype.sum_prod_type, Fintype.sum_bool,
    survivalWeight]
  ring

/-- A geometric root length, with independent column outcomes at its ordered residues. -/
theorem deletion_history_weight (p d₁ d₂ : ℝ) (xs : List (Option DeletionColumn)) :
    wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u) xs =
      ((1 - p) * p ^ xs.length) * wordWeight (deletionSite d₁ d₂) xs := by
  rw [wordLaw, wordWeight_scale]
  ring

theorem deletion_history_normalized (p d₁ d₂ : ℝ)
    (hp : 0 ≤ p ∧ p < 1) (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1) :
    HasSum (wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u)) 1 := by
  apply (word_law_normalized_iff _ (sub_pos.mpr hp.2) _
    (fun u => mul_nonneg hp.1 (deletion_site_nonneg d₁ d₂ h₁ h₂ u))).2
  have hm : columnMass (fun u => p * deletionSite d₁ d₂ u) = p := by
    rw [columnMass, ← Finset.mul_sum]
    change p * columnMass (deletionSite d₁ d₂) = p
    rw [deletion_site_normalized, mul_one]
  exact ⟨by simpa only [hm] using hp.2, by rw [hm]⟩

theorem deletion_half_weights :
    (fun u => (1 / 2 : ℝ) * deletionSite (1 / 2) (1 / 2) u) =
      augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8) := by
  funext u
  cases u with
  | none => norm_num [deletionSite, augmentedWeight]
  | some u => cases u <;> norm_num [deletionSite, augmentedWeight]

/-- This is the probability of one *homologous* visible column. There is no choice of
interleaving or quotient convention in this event. -/
theorem deletion_single_homology_probability :
    erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 4 / 49 := by
  rw [erased_mass_formula _ _ _ (by norm_num) (by norm_num)]
  norm_num [wordWeight]

theorem deletion_single_factor_probability :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 1 / 14 := by
  norm_num [singleFactorMass, wordWeight]

theorem deletion_marginal_disagrees :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] <
      erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] := by
  rw [deletion_single_homology_probability, deletion_single_factor_probability]
  norm_num

/-- Already the distinct histories with at most three root residues outweigh equation (29).
The coefficient n is the number of possible ordered locations of the surviving root residue. -/
theorem deletion_finite_witness :
    (∑ n ∈ Finset.range 3, ((n + 1 : ℕ) : ℝ) * (1 / 2) * (1 / 8) ^ (n + 1)) =
      83 / 1024 ∧ (1 / 14 : ℝ) < 83 / 1024 := by
  norm_num [Finset.sum_range_succ]

theorem short_deletion_fibre (h : List (Option DeletionColumn)) (hh : h ∈ shortDeletionHistories) :
    eraseHidden h = [.both] := by
  simp only [shortDeletionHistories, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem short_deletion_mass :
    (∑ h ∈ shortDeletionHistories,
      wordLaw (1 / 2) (augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8)) h) =
      83 / 1024 := by
  norm_num [shortDeletionHistories, wordLaw, wordWeight, augmentedWeight]

end Deletion

/- Source module: TreeDefs. -/
section TreeDefs

/-- Finite-time pure-insertion branch data. No reversibility or stationary-letter condition. -/
structure InsertionBranch (α : Type*) where
  xi : ℝ
  transition : α → α → ℝ
  inserted : α → ℝ

def BranchValid {α : Type*} [Fintype α] (e : InsertionBranch α) : Prop :=
  (0 ≤ e.xi ∧ e.xi < 1) ∧
  (∀ i j, 0 ≤ e.transition i j) ∧ (∀ i, ∑ j, e.transition i j = 1) ∧
  (∀ j, 0 ≤ e.inserted j) ∧ (∑ j, e.inserted j) = 1

inductive InsertionTree (α : Type*)
  | leaf
  | fork (e f : InsertionBranch α) (left right : InsertionTree α)

def TreeValid {α : Type*} [Fintype α] : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r => BranchValid e ∧ BranchValid f ∧ TreeValid l ∧ TreeValid r

def TreeColumn {α : Type*} : InsertionTree α → Type _
  | .leaf => Option α
  | .fork _ _ l r => TreeColumn l × TreeColumn r

instance treeColumnFintype {α : Type*} [Fintype α] :
    (t : InsertionTree α) → Fintype (TreeColumn t)
  | .leaf => (show Fintype (Option α) from inferInstance)
  | .fork _ _ l r => @instFintypeProd _ _ (treeColumnFintype l) (treeColumnFintype r)

def treeGap {α : Type*} : (t : InsertionTree α) → TreeColumn t
  | .leaf => none
  | .fork _ _ l r => (treeGap l, treeGap r)

def inheritedColumn {α : Type*} [Fintype α] :
    (t : InsertionTree α) → α → TreeColumn t → ℝ
  | .leaf, i, u => if u = some i then 1 else 0
  | .fork e f l r, i, (u, v) =>
      ((1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u) *
      ((1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j v)

/-- One insertion origin, with a gap in the other child. In the deletion-free submodel
all-gap contributions vanish, so this is also the source's clamped recursion. -/
def bornColumn {α : Type*} [Fintype α] :
    (t : InsertionTree α) → TreeColumn t → ℝ
  | .leaf, _ => 0
  | .fork e f l r, (u, v) =>
      (e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u) *
        (if v = treeGap r then 1 else 0) +
      (if u = treeGap l then 1 else 0) *
        (f.xi * (∑ j, f.inserted j * inheritedColumn r j v) + bornColumn r v)

def treeColumnWeight {α : Type*} [Fintype α] (p : ℝ) (pi : α → ℝ)
    (t : InsertionTree α) (u : TreeColumn t) : ℝ :=
  p * (∑ i, pi i * inheritedColumn t i u) + bornColumn t u

def ancestralMass {α : Type*} : InsertionTree α → ℝ
  | .leaf => 1
  | .fork e f l r => ((1 - e.xi) * ancestralMass l) * ((1 - f.xi) * ancestralMass r)

def insertionMass {α : Type*} : InsertionTree α → ℝ
  | .leaf => 0
  | .fork e f l r => e.xi * ancestralMass l + insertionMass l +
      f.xi * ancestralMass r + insertionMass r

def totalDefect {α : Type*} : InsertionTree α → ℝ
  | .leaf => 0
  | .fork e f l r => totalDefect l + totalDefect r +
      (1 - (1 - e.xi) * ancestralMass l) * (1 - (1 - f.xi) * ancestralMass r)

def inactiveTree {α : Type*} : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r => (e.xi = 0 ∧ inactiveTree l) ∧ (f.xi = 0 ∧ inactiveTree r)

/-- All positive insertion parameters can lie on one chosen root-to-leaf path. -/
def singleLineage {α : Type*} : InsertionTree α → Prop
  | .leaf => True
  | .fork e f l r =>
      ((e.xi = 0 ∧ inactiveTree l) ∧ singleLineage r) ∨
      ((f.xi = 0 ∧ inactiveTree r) ∧ singleLineage l)

def terminalMass {α : Type*} (p : ℝ) (t : InsertionTree α) : ℝ :=
  (1 - p) * ancestralMass t

def scalarBranch (x : ℝ) : InsertionBranch Unit :=
  ⟨x, fun _ _ => 1, fun _ => 1⟩

def twoTipTree (x y : ℝ) : InsertionTree Unit :=
  .fork (scalarBranch x) (scalarBranch y) .leaf .leaf

end TreeDefs

/- Source module: TreeColumns. -/
section TreeColumns

variable {α β γ : Type*}

theorem sum_separable [Fintype β] [Fintype γ] (f : β → ℝ) (g : γ → ℝ) :
    (∑ x : β × γ, f x.1 * g x.2) = (∑ x, f x) * (∑ y, g y) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

theorem sum_mixture [Fintype α] [Fintype β] (v : α → ℝ) (r : α → β → ℝ)
    (c : ℝ) (hr : ∀ a, ∑ u, r a u = c) :
    (∑ u, ∑ a, v a * r a u) = (∑ a, v a) * c := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hr]
  rw [← Finset.sum_mul]

theorem inherited_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (i : α) (u : TreeColumn t) : 0 ≤ inheritedColumn t i u := by
  induction t generalizing i with
  | leaf => simp only [inheritedColumn]; split_ifs <;> norm_num
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr he.1.2.le)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (he.2.1 i j) (ihl hl j u.1))))
        (mul_nonneg (sub_nonneg.mpr hf.1.2.le)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (hf.2.1 i j) (ihr hr j u.2))))

theorem born_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (u : TreeColumn t) : 0 ≤ bornColumn t u := by
  induction t with
  | leaf => exact le_rfl
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hu : 0 ≤ (if u.1 = treeGap l then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hv : 0 ≤ (if u.2 = treeGap r then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      exact add_nonneg
        (mul_nonneg (add_nonneg
          (mul_nonneg he.1.1 (Finset.sum_nonneg (fun j _ =>
            mul_nonneg (he.2.2.2.1 j) (inherited_nonneg l hl j u.1)))) (ihl hl u.1)) hv)
        (mul_nonneg hu (add_nonneg
          (mul_nonneg hf.1.1 (Finset.sum_nonneg (fun j _ =>
            mul_nonneg (hf.2.2.2.1 j) (inherited_nonneg r hr j u.2)))) (ihr hr u.2)))

theorem inherited_gap [Fintype α] (t : InsertionTree α) (i : α) :
    inheritedColumn t i (treeGap t) = 0 := by
  induction t generalizing i with
  | leaf => simp [treeGap, inheritedColumn]
  | fork e f l r ihl ihr => simp [treeGap, inheritedColumn, ihl, ihr]

theorem born_gap [Fintype α] (t : InsertionTree α) : bornColumn t (treeGap t) = 0 := by
  induction t with
  | leaf => rfl
  | fork e f l r ihl ihr => simp [treeGap, bornColumn, inherited_gap, ihl, ihr]

theorem inherited_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) (i : α) :
    (∑ u, inheritedColumn t i u) = ancestralMass t := by
  induction t generalizing i with
  | leaf =>
      have eq := @Finset.sum_ite_eq' (TreeColumn (.leaf : InsertionTree α)) ℝ _
        (fun a b => Classical.propDecidable (a = b)) Finset.univ (some i) (fun _ => 1)
      simp only [inheritedColumn, ancestralMass]
      refine eq.trans ?_
      split
      · rfl
      · rename_i notMem
        exact (notMem (Finset.mem_univ _)).elim
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hleft : (∑ u, (1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u) =
          (1 - e.xi) * ancestralMass l := by
        rw [← Finset.mul_sum, sum_mixture _ _ _ (ihl hl), he.2.2.1 i, one_mul]
      have hright : (∑ u, (1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j u) =
          (1 - f.xi) * ancestralMass r := by
        rw [← Finset.mul_sum, sum_mixture _ _ _ (ihr hr), hf.2.2.1 i, one_mul]
      change (∑ u : TreeColumn l × TreeColumn r,
        ((1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u.1) *
        ((1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j u.2)) = _
      rw [sum_separable
        (fun u : TreeColumn l => (1 - e.xi) * ∑ j, e.transition i j * inheritedColumn l j u)
        (fun v : TreeColumn r => (1 - f.xi) * ∑ j, f.transition i j * inheritedColumn r j v)]
      rw [hleft, hright]
      rfl

theorem born_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    (∑ u, bornColumn t u) = insertionMass t := by
  induction t with
  | leaf => simp [bornColumn, insertionMass]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hleft : (∑ u, (e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u)) =
          e.xi * ancestralMass l + insertionMass l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_mixture _ _ _ (inherited_sum l hl), he.2.2.2.2, one_mul, ihl hl]
      have hright : (∑ u, (f.xi * (∑ j, f.inserted j * inheritedColumn r j u) + bornColumn r u)) =
          f.xi * ancestralMass r + insertionMass r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_mixture _ _ _ (inherited_sum r hr), hf.2.2.2.2, one_mul, ihr hr]
      change (∑ u : TreeColumn l × TreeColumn r,
        ((e.xi * (∑ j, e.inserted j * inheritedColumn l j u.1) + bornColumn l u.1) *
          (if u.2 = treeGap r then 1 else 0) +
        (if u.1 = treeGap l then 1 else 0) *
          (f.xi * (∑ j, f.inserted j * inheritedColumn r j u.2) + bornColumn r u.2))) = _
      rw [Finset.sum_add_distrib,
        sum_separable
          (fun u : TreeColumn l => e.xi * (∑ j, e.inserted j * inheritedColumn l j u) + bornColumn l u)
          (fun v : TreeColumn r => if v = treeGap r then 1 else 0),
        sum_separable
          (fun u : TreeColumn l => if u = treeGap l then 1 else 0)
          (fun v : TreeColumn r => f.xi * (∑ j, f.inserted j * inheritedColumn r j v) + bornColumn r v),
        hleft, hright]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, one_mul]
      dsimp [insertionMass]
      ring

theorem tree_column_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1) :
    columnMass (treeColumnWeight p pi t) = p * ancestralMass t + insertionMass t := by
  unfold columnMass treeColumnWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mixture _ _ _ (inherited_sum t ht), hpi, one_mul, born_sum t ht]

theorem tree_column_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p) (pi : α → ℝ) (hpi : ∀ i, 0 ≤ pi i) (u : TreeColumn t) :
    0 ≤ treeColumnWeight p pi t u :=
  add_nonneg (mul_nonneg hp (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hpi i) (inherited_nonneg t ht i u)))) (born_nonneg t ht u)

theorem tree_column_gap [Fintype α] (t : InsertionTree α) (p : ℝ) (pi : α → ℝ) :
    treeColumnWeight p pi t (treeGap t) = 0 := by
  simp [treeColumnWeight, inherited_gap, born_gap]

end TreeColumns

/- Source module: LetterMarginal. -/
section LetterMarginal

variable {α β : Type*}

theorem residue_observation_mask [Fintype α] (d : ℝ) (P : α → α → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (i : α) (b : Bool) :
    (∑ u : Option α, if u.isSome = b then residueObservation d P i u else 0) =
      survivalWeight d b := by
  cases b <;>
    simp [Fintype.sum_option, residueObservation, survivalWeight, ← Finset.mul_sum, hP]

/-- Literal sum over all root and leaf residue identities, leaving only the homology/gap mask. -/
theorem labelled_deletion_mask [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1) (m : Bool × Bool) :
    labelledMaskWeight pi d₁ d₂ P₁ P₂ m = deletionSite d₁ d₂ (deletionPattern m) := by
  rcases m with ⟨b, c⟩
  unfold labelledMaskWeight labelledDeletionSite
  have heq : (fun u : Option α × Option α =>
      if deletionMask u = (b, c) then
        ∑ i, pi i * (residueObservation d₁ P₁ i u.1 * residueObservation d₂ P₂ i u.2)
      else 0) =
      (fun u => ∑ i, pi i *
        ((if u.1.isSome = b then residueObservation d₁ P₁ i u.1 else 0) *
         (if u.2.isSome = c then residueObservation d₂ P₂ i u.2 else 0))) := by
    funext u
    by_cases hu : u.1.isSome = b <;> by_cases hv : u.2.isSome = c <;>
      simp [deletionMask, Prod.mk.injEq, hu, hv]
  rw [heq, Finset.sum_comm]
  have hrow (i : α) : (∑ u : Option α × Option α, pi i *
      ((if u.1.isSome = b then residueObservation d₁ P₁ i u.1 else 0) *
       (if u.2.isSome = c then residueObservation d₂ P₂ i u.2 else 0))) =
      pi i * (survivalWeight d₁ b * survivalWeight d₂ c) := by
    rw [← Finset.mul_sum,
      sum_separable
        (fun u : Option α => if u.isSome = b then residueObservation d₁ P₁ i u else 0)
        (fun v : Option α => if v.isSome = c then residueObservation d₂ P₂ i v else 0),
      residue_observation_mask d₁ P₁ hP₁ i b, residue_observation_mask d₂ P₂ hP₂ i c]
  simp_rw [hrow]
  rw [← Finset.sum_mul, hpi, one_mul, deletion_site_independent]

/-- Column-wise finite pushforward for every word length, proved by distributivity. -/
theorem word_pushforward [Fintype α] (f : α → β) (w : α → ℝ) (n : ℕ) (y : Fin n → β) :
    (∑ x : Fin n → α, if (fun j => f (x j)) = y then ∏ j, w (x j) else 0) =
      ∏ j, ∑ a, if f a = y j then w a else 0 := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.prod_ite_zero, funext_iff]
  by_cases h : ∀ j, f (x j) = y j <;> simp [h]

/-- Hence the original-alphabet masked history law is exactly the same law used by the
one-homology counterexample, for every root length and arbitrary stochastic substitutions. -/
theorem labelled_deletion_mask_word [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1)
    (n : ℕ) (y : Fin n → Bool × Bool) :
    (∑ x : Fin n → (Option α × Option α),
      if (fun j => deletionMask (x j)) = y then
        ∏ j, labelledDeletionSite pi d₁ d₂ P₁ P₂ (x j) else 0) =
      ∏ j, deletionSite d₁ d₂ (deletionPattern (y j)) := by
  convert word_pushforward (@deletionMask α) (labelledDeletionSite pi d₁ d₂ P₁ P₂) n y using 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : (fun j => deletionMask (x j)) = y <;> simp [h]
  · apply Finset.prod_congr rfl
    intro j _
    refine (labelled_deletion_mask pi hpi d₁ d₂ P₁ P₂ hP₁ hP₂ (y j)).symm.trans ?_
    unfold labelledMaskWeight
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : deletionMask a = y j <;> simp [h]

theorem labelled_deletion_geometric_word [Fintype α] (pi : α → ℝ)
    (hpi : (∑ i, pi i) = 1) (p d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1)
    (n : ℕ) (y : Fin n → Bool × Bool) :
    ((1 - p) * p ^ n) *
      (∑ x : Fin n → (Option α × Option α),
        if (fun j => deletionMask (x j)) = y then
          ∏ j, labelledDeletionSite pi d₁ d₂ P₁ P₂ (x j) else 0) =
      wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u)
        (List.ofFn (fun j => deletionPattern (y j))) := by
  rw [labelled_deletion_mask_word pi hpi d₁ d₂ P₁ P₂ hP₁ hP₂ n y,
    wordLaw, wordWeight_scale, List.length_ofFn]
  simp only [wordWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  ring

end LetterMarginal

/- Source module: Branching. -/
section Branching

variable {α : Type*}

theorem unit_product_bounds (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    0 < a * b ∧ a * b ≤ 1 := by
  refine ⟨mul_pos ha.1 hb.1, ?_⟩
  calc
    a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb.2 ha.1.le
    _ ≤ 1 := by simpa only [mul_one] using ha.2

theorem unit_product_eq_one (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hab : a * b ≤ a := by simpa using mul_le_mul_of_nonneg_left hb.2 ha.1.le
    have hba : a * b ≤ b := by simpa using mul_le_mul_of_nonneg_right ha.2 hb.1.le
    exact ⟨le_antisymm ha.2 (by linarith), le_antisymm hb.2 (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; norm_num

theorem ancestral_mass_bounds [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 < ancestralMass t ∧ ancestralMass t ≤ 1 := by
  induction t with
  | leaf => exact ⟨by norm_num [ancestralMass], le_rfl⟩
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      exact unit_product_bounds _ _
        (unit_product_bounds _ _ ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ihl hl))
        (unit_product_bounds _ _ ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ihr hr))

theorem ancestral_mass_one_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    ancestralMass t = 1 ↔ inactiveTree t := by
  induction t with
  | leaf => simp [ancestralMass, inactiveTree]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have hel : 0 < 1 - e.xi ∧ 1 - e.xi ≤ 1 :=
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩
      have hfr : 0 < 1 - f.xi ∧ 1 - f.xi ≤ 1 :=
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩
      have hdl := ancestral_mass_bounds l hl
      have hdr := ancestral_mass_bounds r hr
      rw [ancestralMass, unit_product_eq_one _ _
        (unit_product_bounds _ _ hel hdl) (unit_product_bounds _ _ hfr hdr),
        unit_product_eq_one _ _ hel hdl, unit_product_eq_one _ _ hfr hdr,
        ihl hl, ihr hr]
      simp only [inactiveTree, sub_eq_self]

theorem branch_mass_one_iff [Fintype α] (e : InsertionBranch α) (he : BranchValid e)
    (t : InsertionTree α) (ht : TreeValid t) :
    (1 - e.xi) * ancestralMass t = 1 ↔ e.xi = 0 ∧ inactiveTree t := by
  rw [unit_product_eq_one _ _
    ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds t ht),
    ancestral_mass_one_iff t ht]
  simp only [sub_eq_self]

/-- Additive defect at every fork, without a sign or validity hypothesis. -/
theorem defect_identity (t : InsertionTree α) :
    ancestralMass t + insertionMass t - 1 = totalDefect t := by
  induction t with
  | leaf => norm_num [ancestralMass, insertionMass, totalDefect]
  | fork e f l r ihl ihr =>
      simp only [ancestralMass, insertionMass, totalDefect]
      rw [← ihl, ← ihr]
      ring

theorem defect_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 ≤ totalDefect t := by
  induction t with
  | leaf => exact le_rfl
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have ha := unit_product_bounds _ _
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds l hl)
      have hb := unit_product_bounds _ _
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ancestral_mass_bounds r hr)
      exact add_nonneg (add_nonneg (ihl hl) (ihr hr))
        (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))

theorem inactive_masses (t : InsertionTree α) (ht : inactiveTree t) :
    ancestralMass t = 1 ∧ insertionMass t = 0 ∧ totalDefect t = 0 := by
  induction t with
  | leaf => simp [ancestralMass, insertionMass, totalDefect]
  | fork e f l r ihl ihr =>
      obtain ⟨⟨he, hl⟩, ⟨hf, hr⟩⟩ := ht
      obtain ⟨hdl, hfl, hδl⟩ := ihl hl
      obtain ⟨hdr, hfr, hδr⟩ := ihr hr
      simp [ancestralMass, insertionMass, totalDefect, he, hf, hdl, hdr, hfl, hfr, hδl, hδr]

/-- Sharp structural condition: positive insertion parameters may occur along one lineage only. -/
theorem defect_zero_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    totalDefect t = 0 ↔ singleLineage t := by
  induction t with
  | leaf => simp [totalDefect, singleLineage]
  | fork e f l r ihl ihr =>
      obtain ⟨he, hf, hl, hr⟩ := ht
      have ha := unit_product_bounds _ _
        ⟨sub_pos.mpr he.1.2, by linarith [he.1.1]⟩ (ancestral_mass_bounds l hl)
      have hb := unit_product_bounds _ _
        ⟨sub_pos.mpr hf.1.2, by linarith [hf.1.1]⟩ (ancestral_mass_bounds r hr)
      have hdl := defect_nonneg l hl
      have hdr := defect_nonneg r hr
      have hdab := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
      constructor
      · intro hz
        change totalDefect l + totalDefect r +
          (1 - (1 - e.xi) * ancestralMass l) * (1 - (1 - f.xi) * ancestralMass r) = 0 at hz
        have hzl : totalDefect l = 0 := by linarith
        have hzr : totalDefect r = 0 := by linarith
        have hprod : (1 - (1 - e.xi) * ancestralMass l) *
            (1 - (1 - f.xi) * ancestralMass r) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with ha0 | hb0
        · exact Or.inl ⟨(branch_mass_one_iff e he l hl).mp (by linarith), (ihr hr).mp hzr⟩
        · exact Or.inr ⟨(branch_mass_one_iff f hf r hr).mp (by linarith), (ihl hl).mp hzl⟩
      · intro hs
        rcases hs with ⟨⟨he0, hil⟩, hsr⟩ | ⟨⟨hf0, hir⟩, hsl⟩
        · obtain ⟨hdl1, _, hdl0⟩ := inactive_masses l hil
          have hdr0 := (ihr hr).mpr hsr
          simp [totalDefect, he0, hdl1, hdl0, hdr0]
        · obtain ⟨hdr1, _, hdr0⟩ := inactive_masses r hir
          have hdl0 := (ihl hl).mpr hsl
          simp [totalDefect, hf0, hdr1, hdl0, hdr0]

/-- This theorem is about literal ordered alignments. It makes no claim about a homology quotient
that retains only one representative of incomparable insertion-column orderings. -/
theorem tree_ordered_normalized_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) 1 ↔ singleLineage t := by
  have hC : 0 < terminalMass p t :=
    mul_pos (sub_pos.mpr hp.2) (ancestral_mass_bounds t ht).1
  rw [word_law_normalized_iff _ hC _ (tree_column_nonneg t ht p hp.1 pi hpi0),
    tree_column_sum t ht p pi hpi1, ← defect_zero_iff t ht]
  have hdef := defect_identity t
  dsimp [terminalMass] at hC ⊢
  constructor
  · rintro ⟨_, heq⟩; nlinarith
  · intro hz
    constructor <;> nlinarith

theorem tree_ordered_mass [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1)
    (hS : p * ancestralMass t + insertionMass t < 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t))
      (1 + totalDefect t / (1 - p * ancestralMass t - insertionMass t)) := by
  have hC : 0 < terminalMass p t :=
    mul_pos (sub_pos.mpr hp.2) (ancestral_mass_bounds t ht).1
  have hh := word_law_hasSum _ hC.le _ (tree_column_nonneg t ht p hp.1 pi hpi0)
    (by simpa only [tree_column_sum t ht p pi hpi1] using hS)
  convert hh using 1
  rw [tree_column_sum t ht p pi hpi1]
  have hd : 1 - p * ancestralMass t - insertionMass t ≠ 0 := by linarith
  rw [show 1 - (p * ancestralMass t + insertionMass t) =
    1 - p * ancestralMass t - insertionMass t by ring]
  dsimp [terminalMass]
  field_simp [hd]
  nlinarith [defect_identity t]

theorem tree_ordered_diverges [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : p < 1) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (hS : 1 ≤ p * ancestralMass t + insertionMass t) :
    ¬Summable (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) := by
  apply word_law_not_summable _ (ne_of_gt
    (mul_pos (sub_pos.mpr hp) (ancestral_mass_bounds t ht).1))
  simpa only [tree_column_sum t ht p pi hpi] using hS

end Branching

/- Source module: Main. -/
section Main

theorem two_tip_valid (x y : ℝ) (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) :
    TreeValid (twoTipTree x y) := by
  simpa [twoTipTree, TreeValid, scalarBranch, BranchValid] using And.intro hx hy

theorem two_tip_masses (x y : ℝ) :
    ancestralMass (twoTipTree x y) = (1 - x) * (1 - y) ∧
    insertionMass (twoTipTree x y) = x + y ∧ totalDefect (twoTipTree x y) = x * y := by
  simp [twoTipTree, scalarBranch, ancestralMass, insertionMass, totalDefect]

theorem two_tip_quarter_mass :
    HasSum (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 4) (1 / 4)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 4) (1 / 4))))
      (9 / 7) := by
  have ht := two_tip_valid (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have hh := tree_ordered_mass (twoTipTree (1 / 4) (1 / 4)) ht (1 / 2)
    (by norm_num) (fun _ : Unit => 1) (fun _ => by norm_num) (by simp)
    (by norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass])
  convert hh using 1
  norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass, totalDefect]

theorem two_tip_half_diverges :
    ¬Summable (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 2) (1 / 2)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 2) (1 / 2)))) := by
  apply tree_ordered_diverges _
    (two_tip_valid (1 / 2) (1 / 2) (by norm_num) (by norm_num)) _
    (by norm_num) _ (by simp)
  norm_num [twoTipTree, scalarBranch, ancestralMass, insertionMass]

end Main

end ColumnNormalizationChallenge
