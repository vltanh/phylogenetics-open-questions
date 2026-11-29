module
public import F81Alignment.GTRQuartet
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Tactic.Omega

@[expose] public section
noncomputable section
open scoped BigOperators NNReal
namespace GTRAlignment

/-- A projected column emits at least one representative letter. -/
inductive PairStep where
  | left : State → PairStep
  | right : State → PairStep
  | both : State → State → PairStep
  deriving DecidableEq

namespace PairStep

def leftRow : List PairStep → List State
  | [] => []
  | .left a :: P => a :: leftRow P
  | .right _ :: P => leftRow P
  | .both a _ :: P => a :: leftRow P

def rightRow : List PairStep → List State
  | [] => []
  | .left _ :: P => rightRow P
  | .right b :: P => b :: rightRow P
  | .both _ b :: P => b :: rightRow P

def weight (π : Frequencies) : PairStep → ℝ
  | .left a => π.prob a
  | .right b => π.prob b
  | .both a b => if a = b then π.prob a else harmonic (π.prob a) (π.prob b)

def score (π : Frequencies) (P : List PairStep) : ℝ := (P.map (weight π)).prod

/-- All ordinary pair alignments, with no entirely gapped columns. -/
def enumerate (as bs : List State) : List (List PairStep) :=
  match as, bs with
  | [], [] => [[]]
  | a :: as, [] => (enumerate as []).map (fun P => .left a :: P)
  | [], b :: bs => (enumerate [] bs).map (fun P => .right b :: P)
  | a :: as, b :: bs =>
      (enumerate as (b :: bs)).map (fun P => .left a :: P) ++
      ((enumerate (a :: as) bs).map (fun P => .right b :: P) ++
        (enumerate as bs).map (fun P => .both a b :: P))
termination_by as.length + bs.length

theorem left_mem {P : List PairStep} {as bs : List State}
    (h : P ∈ enumerate as bs) (a : State) : .left a :: P ∈ enumerate (a :: as) bs := by
  cases bs with
  | nil =>
    rw [enumerate]
    exact List.mem_map.mpr ⟨P, h, rfl⟩
  | cons b bs =>
    rw [enumerate]
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨P, h, rfl⟩))

theorem right_mem {P : List PairStep} {as bs : List State}
    (h : P ∈ enumerate as bs) (b : State) : .right b :: P ∈ enumerate as (b :: bs) := by
  cases as with
  | nil =>
    rw [enumerate]
    exact List.mem_map.mpr ⟨P, h, rfl⟩
  | cons a as =>
    rw [enumerate]
    exact List.mem_append.mpr (Or.inr
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨P, h, rfl⟩))))

theorem both_mem {P : List PairStep} {as bs : List State}
    (h : P ∈ enumerate as bs) (a b : State) :
    .both a b :: P ∈ enumerate (a :: as) (b :: bs) := by
  rw [enumerate]
  exact List.mem_append.mpr (Or.inr
    (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨P, h, rfl⟩))))

theorem mem_enumerate (P : List PairStep) : P ∈ enumerate (leftRow P) (rightRow P) := by
  induction P with
  | nil => simp [leftRow, rightRow, enumerate]
  | cons s P ih =>
    cases s with
    | left a => exact left_mem ih a
    | right b => exact right_mem ih b
    | both a b => exact both_mem ih a b

/-- Thirteen projected alignment types: only one contains two paired columns. -/
theorem thirteen_types_bound (π : Frequencies) (P : List PairStep)
    (hl : leftRow P = [0, 1]) (hr : rightRow P = [2, 3]) :
    P = [.both 0 2, .both 1 3] ∨ score π P ≤ 1 / 108 := by
  have hp := mem_enumerate P
  rw [hl, hr] at hp
  simp [enumerate] at hp
  have hsum := π.sum_four
  have hzero := four_singles_bound (π.positive 0) (π.positive 1)
    (π.positive 2) (π.positive 3) hsum
  have hAG := one_pair_bound (π.positive 0) (π.positive 2)
    (π.positive 1) (π.positive 3) (by linarith :
      π.prob 0 + π.prob 2 + π.prob 1 + π.prob 3 = 1)
  have hAT := one_pair_bound (π.positive 0) (π.positive 3)
    (π.positive 1) (π.positive 2) (by linarith :
      π.prob 0 + π.prob 3 + π.prob 1 + π.prob 2 = 1)
  have hCG := one_pair_bound (π.positive 1) (π.positive 2)
    (π.positive 0) (π.positive 3) (by linarith :
      π.prob 1 + π.prob 2 + π.prob 0 + π.prob 3 = 1)
  have hCT := one_pair_bound (π.positive 1) (π.positive 3)
    (π.positive 0) (π.positive 2) (by linarith :
      π.prob 1 + π.prob 3 + π.prob 0 + π.prob 2 = 1)
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    first
    | exact Or.inl rfl
    | apply Or.inr
      norm_num [score, weight]
      nlinarith [hzero, hAG, hAT, hCG, hCT]

end PairStep

def projectColumn (c : Column) : Option PairStep :=
  match c 0, c 2 with
  | none, none => none
  | some a, none => some (.left a)
  | none, some b => some (.right b)
  | some a, some b => some (.both a b)

def projection (A : Alignment) : List PairStep := A.filterMap projectColumn

def projectedScore (π : Frequencies) (A : Alignment) : ℝ :=
  (A.map (fun c => pairWeight π (c 0) (c 2))).prod

theorem projection_left (A : Alignment) : PairStep.leftRow (projection A) = row A 0 := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    cases h₀ : c 0 <;> cases h₂ : c 2 <;>
      simp_all [projection, projectColumn, PairStep.leftRow, row]

theorem projection_right (A : Alignment) : PairStep.rightRow (projection A) = row A 2 := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    cases h₀ : c 0 <;> cases h₂ : c 2 <;>
      simp_all [projection, projectColumn, PairStep.rightRow, row]

theorem projectedScore_eq (π : Frequencies) (A : Alignment) :
    projectedScore π A = PairStep.score π (projection A) := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    cases h₀ : c 0 <;> cases h₂ : c 2 <;>
      simp_all [projectedScore, projection, projectColumn, PairStep.score, PairStep.weight, pairWeight]

theorem likelihood_nonneg (K : ReversibleSemigroup) (l : QuartetLengths) (A : Alignment) :
    0 ≤ likelihood K l A := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact site_nonneg K l c

theorem likelihood_le_projected (K : ReversibleSemigroup) (l : QuartetLengths) (A : Alignment) :
    likelihood K l A ≤ projectedScore K.freq A := by
  exact List.prod_map_le_prod_map₀ (site K l) (fun c => pairWeight K.freq (c 0) (c 2))
    (fun c _ => site_nonneg K l c) (fun c _ => site_le_weight K l c)

/-- Any additional full column with both representatives missing contributes its own factor. -/
theorem likelihood_le_extra (K : ReversibleSemigroup) (l : QuartetLengths)
    (A : Alignment) (M : ℝ) (hM : 0 ≤ M) :
    (∃ c ∈ A, c 0 = none ∧ c 2 = none ∧ site K l c ≤ M) →
      likelihood K l A ≤ M * projectedScore K.freq A := by
  induction A with
  | nil => simp
  | cons c A ih =>
    rintro ⟨d, hd, hd₀, hd₂, hdM⟩
    rcases List.mem_cons.mp hd with hdc | hd
    · subst d
      change site K l c * likelihood K l A ≤
        M * (pairWeight K.freq (c 0) (c 2) * projectedScore K.freq A)
      rw [hd₀, hd₂, pairWeight, one_mul]
      exact mul_le_mul hdM (likelihood_le_projected K l A) (likelihood_nonneg K l A) hM
    · have ht := ih ⟨d, hd, hd₀, hd₂, hdM⟩
      change site K l c * likelihood K l A ≤
        M * (pairWeight K.freq (c 0) (c 2) * projectedScore K.freq A)
      calc
        site K l c * likelihood K l A ≤
            pairWeight K.freq (c 0) (c 2) * (M * projectedScore K.freq A) :=
          mul_le_mul (site_le_weight K l c) ht (likelihood_nonneg K l A)
            (pairWeight_nonneg K.freq (c 0) (c 2))
        _ = M * (pairWeight K.freq (c 0) (c 2) * projectedScore K.freq A) := by ring

theorem projection_length (A : Alignment) :
    (∀ c ∈ A, ¬ (c 0 = none ∧ c 2 = none)) → (projection A).length = A.length := by
  induction A with
  | nil => intro _; rfl
  | cons c A ih =>
    intro h
    have hc := h c (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    cases h₀ : c 0 <;> cases h₂ : c 2
    · exact False.elim (hc ⟨h₀, h₂⟩)
    all_goals simpa [projection, projectColumn, h₀, h₂] using congrArg Nat.succ ht

end GTRAlignment
