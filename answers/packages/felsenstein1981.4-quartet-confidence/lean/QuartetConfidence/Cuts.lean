module

public import QuartetConfidence.Bound

@[expose] public section

open scoped BigOperators

namespace QuartetConfidence

/-- Edges 0 to 3 are pendant and edge 4 joins the two interior vertices.
The generating split is 01|23. -/
abbrev Cuts := Fin 5 → Bool

def sameBlock (c : Cuts) (i j : Fin 4) : Bool :=
  i == j || (!c i.castSucc && !c j.castSucc && (i.val / 2 == j.val / 2 || !c 4))

def firstCompatible (c : Cuts) : Bool :=
  !(sameBlock c 0 1 || sameBlock c 0 3 || sameBlock c 2 1 || sameBlock c 2 3)

def secondCompatible (c : Cuts) : Bool :=
  !(sameBlock c 0 1 || sameBlock c 0 2 || sameBlock c 3 1 || sameBlock c 3 2)

def firstPaired (c : Cuts) : Bool := sameBlock c 0 2 || sameBlock c 1 3

def secondPaired (c : Cuts) : Bool := sameBlock c 0 3 || sameBlock c 1 2

def threeBlockCount (c : Cuts) : ℕ :=
  (if firstCompatible c && firstPaired c then 1 else 0) +
  (if secondCompatible c && secondPaired c then 1 else 0)

def fourBlockCount (c : Cuts) : ℕ :=
  (if firstCompatible c && !firstPaired c then 1 else 0) +
  (if secondCompatible c && !secondPaired c then 1 else 0)

theorem compatible_wrong_pairs {c : Cuts} :
    (firstCompatible c = true → !(sameBlock c 0 2 && sameBlock c 1 3) = true) ∧
    (secondCompatible c = true → !(sameBlock c 0 3 && sameBlock c 1 2) = true) := by
  have h : ∀ d : Cuts,
      (firstCompatible d = true → !(sameBlock d 0 2 && sameBlock d 1 3) = true) ∧
      (secondCompatible d = true → !(sameBlock d 0 3 && sameBlock d 1 2) = true) := by
    decide +kernel
  exact h c

theorem cut_classification (c : Cuts) :
    (threeBlockCount c, fourBlockCount c) = (0, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (1, 0) ∨
    (threeBlockCount c, fourBlockCount c) = (0, 2) := by
  have h : ∀ d : Cuts, (threeBlockCount d, fourBlockCount d) = (0, 0) ∨
      (threeBlockCount d, fourBlockCount d) = (1, 0) ∨
      (threeBlockCount d, fourBlockCount d) = (0, 2) := by
    decide +kernel
  exact h c

def conditionalWrong {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) (c : Cuts) : ℝ :=
  (threeBlockCount c : ℝ) * bound π + (fourBlockCount c : ℝ) * pairMass π

theorem conditional_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) (c : Cuts) :
    conditionalWrong π c ≤ bound π := by
  rcases cut_classification c with h | h | h
  all_goals
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [conditionalWrong, h₁, h₂]
    norm_num
  · exact bound_nonneg π hn hs
  · exact singleton_wrong_le_bound π hn hs

def boundaryCuts (e : Fin 5) : Bool := e == 1 || e == 3

theorem boundary_wrong_mass {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) :
    conditionalWrong π boundaryCuts = bound π := by
  have h₁ : threeBlockCount boundaryCuts = 1 := by decide +kernel
  have h₂ : fourBlockCount boundaryCuts = 0 := by decide +kernel
  rw [conditionalWrong, h₁, h₂]
  norm_num

theorem site_wrong_le {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong π c) ≤ bound π := by
  calc
    _ ≤ ∑ c, w c * bound π :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (conditional_wrong_le π hn hs c) (hw c))
    _ = bound π := by rw [← Finset.sum_mul, total, one_mul]

end QuartetConfidence
