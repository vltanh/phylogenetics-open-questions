import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace NestedGaps

abbrev Alignment (a : Type) (n : ℕ) := List (Fin n → Option a)

def Valid {a : Type} {n : ℕ} (words : Fin n → List a) (A : Alignment a n) : Prop :=
  (∀ i, (A.filterMap fun col => col i) = words i) ∧
    ∀ col ∈ A, ∃ i, (col i).isSome = true

structure Affine (a : Type) where
  letter : a → a → ℝ
  reward : ℝ
  openCost : ℝ
  extendCost : ℝ

def Strict {a : Type} (model : Affine a) : Prop :=
  0 < model.reward ∧ 0 < model.openCost ∧ 0 ≤ model.extendCost ∧
    (∀ x, model.letter x x = model.reward) ∧
    ∀ x y, x ≠ y → model.letter x y < model.reward

noncomputable def pairScore {a : Type} (model : Affine a) (previous : Option Bool) :
    List (Option a × Option a) → ℝ
  | [] => 0
  | (none, none) :: rest => pairScore model previous rest
  | (some x, some y) :: rest => model.letter x y + pairScore model none rest
  | (none, some _) :: rest =>
      pairScore model (some false) rest - model.extendCost -
        (if previous = some false then 0 else model.openCost)
  | (some _, none) :: rest =>
      pairScore model (some true) rest - model.extendCost -
        (if previous = some true then 0 else model.openCost)

noncomputable def score {a : Type} {n : ℕ} (model : Affine a) (weight : Fin n → Fin n → ℝ)
    (A : Alignment a n) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    weight ij.1 ij.2 *
      pairScore model none (A.map fun col => (col ij.1, col ij.2))

noncomputable def upper {a : Type} {n : ℕ} (model : Affine a) (weight : Fin n → Fin n → ℝ)
    (words : Fin n → List a) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    let i := (words ij.1).length
    let j := (words ij.2).length
    weight ij.1 ij.2 * (model.reward * ((min i j : ℕ) : ℝ) -
      model.extendCost * (max i j - min i j : ℕ) - (if i = j then 0 else model.openCost))

def gap {a : Type} {n : ℕ} (words : Fin n → List a) (ref i : Fin n) : ℕ :=
  (words ref).length - (words i).length

def delete {a : Type} (word : List a) (start len : ℕ) : List a :=
  word.take start ++ word.drop (start + len)

def NestedStarts {a : Type} {n : ℕ} (words : Fin n → List a) (ref : Fin n)
    (start : Fin n → ℕ) : Prop :=
  (∀ i, start i + gap words ref i ≤ (words ref).length ∧
    delete (words ref) (start i) (gap words ref i) = words i ∧
    (gap words ref i = 0 → start i = 0)) ∧
  ∀ i j, 0 < gap words ref i → gap words ref i ≤ gap words ref j →
    start j ≤ start i ∧ start i + gap words ref i ≤ start j + gap words ref j

def place {a : Type} {n : ℕ} (words : Fin n → List a) (ref : Fin n)
    (start : Fin n → ℕ) : Alignment a n :=
  List.ofFn fun k : Fin (words ref).length => fun i =>
    if start i ≤ k.val ∧ k.val < start i + gap words ref i
    then none else some ((words ref).get k)

def Feasible {k : ℕ} (g lo hi x : Fin k → ℤ) : Prop :=
  (∀ j, lo j ≤ x j ∧ x j ≤ hi j) ∧
  ∀ i j, i ≤ j → x j ≤ x i ∧ x i + g i ≤ x j + g j

def lowEnvelope {k : ℕ} (g lo : Fin (k+1) → ℤ) (j : Fin (k+1)) : ℤ :=
  Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ (fun i => lo i - max 0 (g j - g i))

def highEnvelope {k : ℕ} (g hi : Fin (k+1) → ℤ) (j : Fin (k+1)) : ℤ :=
  Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun i => hi i + max 0 (g i - g j))

def OneMove {k : ℕ} (x y : Fin k → ℤ) : Prop :=
  ∃ i, |x i - y i| = 1 ∧ ∀ j, j ≠ i → x j = y j

def PureStarts {N k : ℕ} (g : Fin (k+1) → ℕ)
    (x : Fin (k+1) → Fin (N+1)) : Prop :=
  (∀ j, (x j).val + g j ≤ N) ∧
    ∀ i j, i ≤ j →
      (x j).val ≤ (x i).val ∧ (x i).val + g i ≤ (x j).val + g j

def InChain {N k : ℕ} (g : ℕ → ℕ) (x : Fin (k+1) → Fin (N+1)) : Prop :=
  ∀ i : Fin k, (x i.succ).val ≤ (x i.castSucc).val ∧
    (x i.castSucc).val + g i.val ≤ (x i.succ).val + g (i.val+1)

noncomputable def forward (N : ℕ) (g : ℕ → ℕ) (w : ℕ → ℕ → ℝ) :
    (j start : ℕ) → ℝ
  | 0, start => w 0 start
  | j+1, start =>
      w (j+1) start * ∑ t : Fin (N+1),
        if start ≤ t.val ∧ t.val + g j ≤ start + g (j+1)
        then forward N g w j t.val else 0

noncomputable def backward (N : ℕ) (g : ℕ → ℕ) (w : ℕ → ℕ → ℝ) :
    (remaining j start : ℕ) → ℝ
  | 0, _, _ => 1
  | remaining+1, j, start =>
      ∑ t : Fin (N+1),
        if t.val ≤ start ∧ start + g j ≤ t.val + g (j+1)
        then w (j+1) t.val * backward N g w remaining (j+1) t.val else 0


noncomputable def pureCount {N k : ℕ} (g : Fin (k+1) → ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (k+1) → Fin (N+1))).filter
    (fun x => PureStarts g x)).card

noncomputable def sumAt (N k : ℕ) (g : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (j : Fin (k+1)) (s : Fin (N+1)) : ℝ := by
  classical
  exact ∑ x : Fin (k+1) → Fin (N+1),
    if InChain g x ∧ x j = s then ∏ i, w i.val (x i).val else 0

end NestedGaps
