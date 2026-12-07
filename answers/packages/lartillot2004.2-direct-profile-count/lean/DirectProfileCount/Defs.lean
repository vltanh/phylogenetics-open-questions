module

public import Mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DirectProfileCount

def rising (gamma : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (gamma + j)

def falling (k h : ℕ) : ℝ :=
  ∏ j ∈ Finset.range h, ((k - j : ℕ) : ℝ)

abbrev Labeling (n : ℕ) := Fin n → Fin n

/-- An occupied block is labelled by its own least site. -/
def canonical {n : ℕ} (labels : Labeling n) : Prop :=
  ∀ i, labels (labels i) = labels i ∧ labels i ≤ i

def labelsUsed {n : ℕ} (labels : Labeling n) : Finset (Fin n) :=
  Finset.univ.image labels

def blockSize {n : ℕ} (labels : Labeling n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i => labels i = j).card

def partitionWeight {n : ℕ} (gamma : ℝ) (labels : Labeling n) : ℝ :=
  ∏ j ∈ labelsUsed labels, rising gamma (blockSize labels j)

def countWeight (gamma : ℝ) (n h : ℕ) : ℝ := by
  classical
  exact ∑ z ∈ (Finset.univ : Finset (Labeling n)).filter
    (fun labels => canonical labels ∧ (labelsUsed labels).card = h),
    partitionWeight gamma z

def occupiedMass {n : ℕ} (gamma : ℝ) (target : ℕ → ℝ) (labels : Labeling n) : ℝ :=
  let h := (labelsUsed labels).card
  target h / countWeight gamma n h * partitionWeight gamma labels

def occupiedDegreeMass (gamma : ℝ) (target : ℕ → ℝ) (n h : ℕ) : ℝ := by
  classical
  exact ∑ z : Labeling n, if canonical z ∧ (labelsUsed z).card = h
    then occupiedMass gamma target z else 0

def occupiedFromCapacity (gamma : ℝ) (n h k : ℕ) : ℝ :=
  falling k h * countWeight gamma n h / rising (gamma * k) n

def suffixWeight (gamma : ℝ) (terminal : ℕ → ℝ) (n h : ℕ) : ℕ → ℝ
  | 0 => terminal h
  | m + 1 =>
    ((n : ℝ) + gamma * h) * suffixWeight gamma terminal (n + 1) h m +
      gamma * suffixWeight gamma terminal (n + 1) (h + 1) m

def joinWeight (gamma : ℝ) (terminal : ℕ → ℝ) (n h blockSize m : ℕ) : ℝ :=
  ((blockSize : ℝ) + gamma) * suffixWeight gamma terminal (n + 1) h m

def birthWeight (gamma : ℝ) (terminal : ℕ → ℝ) (n h m : ℕ) : ℝ :=
  gamma * suffixWeight gamma terminal (n + 1) (h + 1) m

def accepts (oldLikelihood newLikelihood : ℝ) : ℝ :=
  min 1 (newLikelihood / oldLikelihood)

end DirectProfileCount
