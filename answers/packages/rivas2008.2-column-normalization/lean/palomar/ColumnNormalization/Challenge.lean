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

@[simp] theorem wordWeight_nil (w : α → ℝ) : wordWeight w [] = 1 := by
  sorry

@[simp] theorem wordWeight_cons (w : α → ℝ) (a : α) (xs : List α) :
    wordWeight w (a :: xs) = w a * wordWeight w xs := by
  sorry

theorem wordWeight_append (w : α → ℝ) (xs ys : List α) :
    wordWeight w (xs ++ ys) = wordWeight w xs * wordWeight w ys := by
  sorry

theorem wordWeight_nonneg (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (xs : List α) :
    0 ≤ wordWeight w xs := by
  sorry

theorem wordWeight_scale (c : ℝ) (w : α → ℝ) (xs : List α) :
    wordWeight (fun a => c * w a) xs = c ^ xs.length * wordWeight w xs := by
  sorry

theorem word_sum_length [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    (∑ x : Fin n → α, wordLaw C w (List.ofFn x)) = C * columnMass w ^ n := by
  sorry

theorem word_length_hasSum [Fintype α] (C : ℝ) (w : α → ℝ) (n : ℕ) :
    HasSum (fun x : Fin n → α => wordLaw C w (List.ofFn x))
      (C * columnMass w ^ n) := by
  sorry

theorem word_law_hasSum [Fintype α] (C : ℝ) (hC : 0 ≤ C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hT : columnMass w < 1) :
    HasSum (wordLaw C w) (C / (1 - columnMass w)) := by
  sorry

theorem word_law_normalized_iff [Fintype α] (C : ℝ) (hC : 0 < C)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw C w) 1 ↔ columnMass w < 1 ∧ C = 1 - columnMass w := by
  sorry

theorem word_law_not_summable [Fintype α] (C : ℝ) (hC : C ≠ 0)
    (w : α → ℝ) (hT : 1 ≤ columnMass w) :
    ¬Summable (wordLaw C w) := by
  sorry

theorem activity_normalized [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    HasSum (wordLaw (canonicalActivity (columnMass w))
      (fun a => canonicalActivity (columnMass w) * w a)) 1 := by
  sorry

theorem product_hasSum_nonneg (f : α → ℝ) (g : β → ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) {F G : ℝ}
    (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun x : α × β => f x.1 * g x.2) (F * G) := by
  sorry


end WordLaw

/- Source module: Erasure. -/
section Erasure

variable {α : Type*}

@[simp] theorem eraseHidden_nil : eraseHidden ([] : List (Option α)) = [] := by
  sorry

@[simp] theorem eraseHidden_none (xs : List (Option α)) :
    eraseHidden (none :: xs) = eraseHidden xs := by
  sorry

@[simp] theorem eraseHidden_some (a : α) (xs : List (Option α)) :
    eraseHidden (some a :: xs) = a :: eraseHidden xs := by
  sorry

theorem eraseHidden_inflate (xs : List α) (r : GapRuns xs) :
    eraseHidden (inflate xs r) = xs := by
  sorry

theorem run_prefix_injective (a : α) (n m : ℕ) (u v : List (Option α))
    (h : List.replicate n none ++ some a :: u =
      List.replicate m none ++ some a :: v) : n = m ∧ u = v := by
  sorry

theorem inflate_injective (xs : List α) : Function.Injective (inflate xs) := by
  sorry

theorem inflate_surjective_fiber (xs : List α) (h : List (Option α))
    (he : eraseHidden h = xs) : ∃ r : GapRuns xs, inflate xs r = h := by
  sorry

def inflateEquiv (xs : List α) : GapRuns xs ≃ ErasureFiber xs :=
  Equiv.ofBijective (fun r => ⟨inflate xs r, eraseHidden_inflate xs r⟩)
    ⟨fun r s h => inflate_injective xs (congrArg Subtype.val h),
      fun h => by
        obtain ⟨r, hr⟩ := inflate_surjective_fiber xs h.val h.property
        exact ⟨r, Subtype.ext hr⟩⟩

theorem runWeight_nonneg (g : ℝ) (hg : 0 ≤ g) (xs : List α) (r : GapRuns xs) :
    0 ≤ runWeight g xs r := by
  sorry

theorem wordWeight_replicate (w : α → ℝ) (n : ℕ) (a : α) :
    wordWeight w (List.replicate n a) = w a ^ n := by
  sorry

theorem wordWeight_inflate (g : ℝ) (v : α → ℝ) (xs : List α) (r : GapRuns xs) :
    wordWeight (augmentedWeight g v) (inflate xs r) =
      wordWeight v xs * runWeight g xs r := by
  sorry

theorem gap_runs_hasSum (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (runWeight g xs) ((1 - g)⁻¹ ^ (xs.length + 1)) := by
  sorry

theorem erased_mass_hasSum (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    HasSum (fun h : ErasureFiber xs => wordLaw C (augmentedWeight g v) h.val)
      (C / (1 - g) ^ (xs.length + 1) * wordWeight v xs) := by
  sorry

theorem erased_mass_formula (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (xs : List α) :
    erasedMass C g v xs = C / (1 - g) ^ (xs.length + 1) * wordWeight v xs := by
  sorry

theorem erased_mass_as_word_law (C g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1) :
    erasedMass C g v = wordLaw (C / (1 - g)) (fun a => v a / (1 - g)) := by
  sorry

theorem erased_mass_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (erasedMass (1 - g - columnMass v) g v) 1 := by
  sorry

theorem activity_erased_normalized [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) :
    HasSum (erasedMass (canonicalActivity (g + columnMass v))
      (canonicalActivity (g + columnMass v) * g)
      (fun a => canonicalActivity (g + columnMass v) * v a)) 1 := by
  sorry

theorem single_factor_total_mass [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg0 : 0 ≤ g) (hv : ∀ a, 0 ≤ v a) (hT : g + columnMass v < 1) :
    HasSum (singleFactorMass (1 - g - columnMass v) g v)
      (1 - g * columnMass v / ((1 - g) * (1 - columnMass v))) := by
  sorry

theorem single_factor_mass_lt_one [Fintype α] (g : ℝ) (v : α → ℝ)
    (hg : 0 < g) (hv : ∀ a, 0 ≤ v a) (hS : 0 < columnMass v)
    (hT : g + columnMass v < 1) :
    (∑' xs, singleFactorMass (1 - g - columnMass v) g v xs) < 1 := by
  sorry

theorem single_factor_correct_iff [Fintype α] (C g : ℝ) (hC : 0 < C)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (v : α → ℝ) (_hv : ∀ a, 0 ≤ v a) :
    (∀ xs, erasedMass C g v xs = singleFactorMass C g v xs) ↔
      g = 0 ∨ ∀ a, v a = 0 := by
  sorry


end Erasure

/- Source module: Deletion. -/
section Deletion

theorem deletionPattern_bijective : Function.Bijective deletionPattern := by
  sorry

theorem deletion_site_independent (d₁ d₂ : ℝ) (x : Bool × Bool) :
    deletionSite d₁ d₂ (deletionPattern x) =
      survivalWeight d₁ x.1 * survivalWeight d₂ x.2 := by
  sorry

theorem deletion_site_nonneg (d₁ d₂ : ℝ)
    (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1)
    (u : Option DeletionColumn) : 0 ≤ deletionSite d₁ d₂ u := by
  sorry

theorem deletion_site_normalized (d₁ d₂ : ℝ) : columnMass (deletionSite d₁ d₂) = 1 := by
  sorry

theorem deletion_history_weight (p d₁ d₂ : ℝ) (xs : List (Option DeletionColumn)) :
    wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u) xs =
      ((1 - p) * p ^ xs.length) * wordWeight (deletionSite d₁ d₂) xs := by
  sorry

theorem deletion_history_normalized (p d₁ d₂ : ℝ)
    (hp : 0 ≤ p ∧ p < 1) (h₁ : 0 ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ d₂ ∧ d₂ ≤ 1) :
    HasSum (wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u)) 1 := by
  sorry

theorem deletion_half_weights :
    (fun u => (1 / 2 : ℝ) * deletionSite (1 / 2) (1 / 2) u) =
      augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8) := by
  sorry

theorem deletion_single_homology_probability :
    erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 4 / 49 := by
  sorry

theorem deletion_single_factor_probability :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] = 1 / 14 := by
  sorry

theorem deletion_marginal_disagrees :
    singleFactorMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] <
      erasedMass (1 / 2) (1 / 8) (fun _ : DeletionColumn => 1 / 8) [.both] := by
  sorry

theorem deletion_finite_witness :
    (∑ n ∈ Finset.range 3, ((n + 1 : ℕ) : ℝ) * (1 / 2) * (1 / 8) ^ (n + 1)) =
      83 / 1024 ∧ (1 / 14 : ℝ) < 83 / 1024 := by
  sorry

theorem short_deletion_fibre (h : List (Option DeletionColumn)) (hh : h ∈ shortDeletionHistories) :
    eraseHidden h = [.both] := by
  sorry

theorem short_deletion_mass :
    (∑ h ∈ shortDeletionHistories,
      wordLaw (1 / 2) (augmentedWeight (1 / 8) (fun _ : DeletionColumn => 1 / 8)) h) =
      83 / 1024 := by
  sorry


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
  sorry

theorem sum_mixture [Fintype α] [Fintype β] (v : α → ℝ) (r : α → β → ℝ)
    (c : ℝ) (hr : ∀ a, ∑ u, r a u = c) :
    (∑ u, ∑ a, v a * r a u) = (∑ a, v a) * c := by
  sorry

theorem inherited_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (i : α) (u : TreeColumn t) : 0 ≤ inheritedColumn t i u := by
  sorry

theorem born_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (u : TreeColumn t) : 0 ≤ bornColumn t u := by
  sorry

theorem inherited_gap [Fintype α] (t : InsertionTree α) (i : α) :
    inheritedColumn t i (treeGap t) = 0 := by
  sorry

theorem born_gap [Fintype α] (t : InsertionTree α) : bornColumn t (treeGap t) = 0 := by
  sorry

theorem inherited_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) (i : α) :
    (∑ u, inheritedColumn t i u) = ancestralMass t := by
  sorry

theorem born_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    (∑ u, bornColumn t u) = insertionMass t := by
  sorry

theorem tree_column_sum [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1) :
    columnMass (treeColumnWeight p pi t) = p * ancestralMass t + insertionMass t := by
  sorry

theorem tree_column_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p) (pi : α → ℝ) (hpi : ∀ i, 0 ≤ pi i) (u : TreeColumn t) :
    0 ≤ treeColumnWeight p pi t u := by
  sorry

theorem tree_column_gap [Fintype α] (t : InsertionTree α) (p : ℝ) (pi : α → ℝ) :
    treeColumnWeight p pi t (treeGap t) = 0 := by
  sorry


end TreeColumns

/- Source module: LetterMarginal. -/
section LetterMarginal

variable {α β : Type*}

theorem residue_observation_mask [Fintype α] (d : ℝ) (P : α → α → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (i : α) (b : Bool) :
    (∑ u : Option α, if u.isSome = b then residueObservation d P i u else 0) =
      survivalWeight d b := by
  sorry

theorem labelled_deletion_mask [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1) (m : Bool × Bool) :
    labelledMaskWeight pi d₁ d₂ P₁ P₂ m = deletionSite d₁ d₂ (deletionPattern m) := by
  sorry

theorem word_pushforward [Fintype α] (f : α → β) (w : α → ℝ) (n : ℕ) (y : Fin n → β) :
    (∑ x : Fin n → α, if (fun j => f (x j)) = y then ∏ j, w (x j) else 0) =
      ∏ j, ∑ a, if f a = y j then w a else 0 := by
  sorry

theorem labelled_deletion_mask_word [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1)
    (n : ℕ) (y : Fin n → Bool × Bool) :
    (∑ x : Fin n → (Option α × Option α),
      if (fun j => deletionMask (x j)) = y then
        ∏ j, labelledDeletionSite pi d₁ d₂ P₁ P₂ (x j) else 0) =
      ∏ j, deletionSite d₁ d₂ (deletionPattern (y j)) := by
  sorry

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
  sorry


end LetterMarginal

/- Source module: Branching. -/
section Branching

variable {α : Type*}

theorem unit_product_bounds (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    0 < a * b ∧ a * b ≤ 1 := by
  sorry

theorem unit_product_eq_one (a b : ℝ) (ha : 0 < a ∧ a ≤ 1) (hb : 0 < b ∧ b ≤ 1) :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  sorry

theorem ancestral_mass_bounds [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 < ancestralMass t ∧ ancestralMass t ≤ 1 := by
  sorry

theorem ancestral_mass_one_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    ancestralMass t = 1 ↔ inactiveTree t := by
  sorry

theorem branch_mass_one_iff [Fintype α] (e : InsertionBranch α) (he : BranchValid e)
    (t : InsertionTree α) (ht : TreeValid t) :
    (1 - e.xi) * ancestralMass t = 1 ↔ e.xi = 0 ∧ inactiveTree t := by
  sorry

theorem defect_identity (t : InsertionTree α) :
    ancestralMass t + insertionMass t - 1 = totalDefect t := by
  sorry

theorem defect_nonneg [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    0 ≤ totalDefect t := by
  sorry

theorem inactive_masses (t : InsertionTree α) (ht : inactiveTree t) :
    ancestralMass t = 1 ∧ insertionMass t = 0 ∧ totalDefect t = 0 := by
  sorry

theorem defect_zero_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t) :
    totalDefect t = 0 ↔ singleLineage t := by
  sorry

theorem tree_ordered_normalized_iff [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) 1 ↔ singleLineage t := by
  sorry

theorem tree_ordered_mass [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : 0 ≤ p ∧ p < 1) (pi : α → ℝ)
    (hpi0 : ∀ i, 0 ≤ pi i) (hpi1 : (∑ i, pi i) = 1)
    (hS : p * ancestralMass t + insertionMass t < 1) :
    HasSum (wordLaw (terminalMass p t) (treeColumnWeight p pi t))
      (1 + totalDefect t / (1 - p * ancestralMass t - insertionMass t)) := by
  sorry

theorem tree_ordered_diverges [Fintype α] (t : InsertionTree α) (ht : TreeValid t)
    (p : ℝ) (hp : p < 1) (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (hS : 1 ≤ p * ancestralMass t + insertionMass t) :
    ¬Summable (wordLaw (terminalMass p t) (treeColumnWeight p pi t)) := by
  sorry


end Branching

/- Source module: Main. -/
section Main

theorem two_tip_valid (x y : ℝ) (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) :
    TreeValid (twoTipTree x y) := by
  sorry

theorem two_tip_masses (x y : ℝ) :
    ancestralMass (twoTipTree x y) = (1 - x) * (1 - y) ∧
    insertionMass (twoTipTree x y) = x + y ∧ totalDefect (twoTipTree x y) = x * y := by
  sorry

theorem two_tip_quarter_mass :
    HasSum (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 4) (1 / 4)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 4) (1 / 4))))
      (9 / 7) := by
  sorry

theorem two_tip_half_diverges :
    ¬Summable (wordLaw (terminalMass (1 / 2) (twoTipTree (1 / 2) (1 / 2)))
      (treeColumnWeight (1 / 2) (fun _ : Unit => 1) (twoTipTree (1 / 2) (1 / 2)))) := by
  sorry


end Main

end ColumnNormalizationChallenge
