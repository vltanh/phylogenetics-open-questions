module
public import F81Alignment.GTRSemigroup
public import F81Alignment.GTRNumerics
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open scoped BigOperators NNReal
namespace GTRAlignment

/-- Explicit finite index avoids module-local numeral proof caches in copied definitions. -/
def canonicalIndex (n : ℕ) : State := ⟨n % 4, Nat.mod_lt n (Nat.succ_pos 3)⟩

abbrev Column := Fin 4 → Option State
abbrev Alignment := List Column

/-- The wrong quartet has cherries {0,2} and {1,3}. -/
structure QuartetLengths where
  left₀ : ℝ≥0
  left₂ : ℝ≥0
  middle : ℝ≥0
  right₁ : ℝ≥0
  right₃ : ℝ≥0

/-- A gap is marginalized, so its conditional probability is one. -/
def emission (K : ReversibleSemigroup) (t : ℝ≥0) (x : State) : Option State → ℝ
  | none => 1
  | some a => K.kernel t x a

def singletonWeight (π : Frequencies) : Option State → ℝ
  | none => 1
  | some a => π.prob a

/-- Marginal upper bound for one column of the two representative sequences. -/
def pairWeight (π : Frequencies) : Option State → Option State → ℝ
  | none, none => 1
  | some a, none => π.prob a
  | none, some b => π.prob b
  | some a, some b => if a = b then π.prob a else harmonic (π.prob a) (π.prob b)

def pairEvidence (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : ℝ :=
  ∑ x, K.freq.prob x * (emission K s x a * emission K t x b)

/-- Standard pruning across the internal edge, conditional subtrees f and g. -/
def bridge (K : ReversibleSemigroup) (t : ℝ≥0) (f g : State → ℝ) : ℝ :=
  ∑ x, K.freq.prob x * f x * (∑ y, K.kernel t x y * g y)

/-- Actual four-leaf pruning likelihood on split {0,2}|{1,3}. -/
def site (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) : ℝ :=
  bridge K l.middle
    (fun x => emission K l.left₀ x (c 0) * emission K l.left₂ x (c 2))
    (fun y => emission K l.right₁ y (c 1) * emission K l.right₃ y (c 3))

def likelihood (K : ReversibleSemigroup) (l : QuartetLengths) (A : Alignment) : ℝ :=
  (A.map (site K l)).prod

def row (A : Alignment) (i : Fin 4) : List State := A.filterMap (fun c => c i)

def input : Fin 4 → List State :=
  ![[canonicalIndex 0, canonicalIndex 1], [canonicalIndex 0, canonicalIndex 1],
    [canonicalIndex 2, canonicalIndex 3], [canonicalIndex 2, canonicalIndex 3]]
def Fits (A : Alignment) : Prop := ∀ i, row A i = input i

def FullColumn (c : Column) : Prop := ∃ i, c i ≠ none

def NoAllGapColumns (A : Alignment) : Prop := ∀ c ∈ A, FullColumn c

namespace Frequencies

theorem sum_four (π : Frequencies) :
    π.prob 0 + π.prob 1 + π.prob 2 + π.prob 3 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc] using π.total

theorem le_thirteen (π : Frequencies) (h : ∀ a, 1 / 16 ≤ π.prob a) (a : State) :
    π.prob a ≤ 13 / 16 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have hs := π.sum_four
  fin_cases a <;> norm_num at * <;> linarith

end Frequencies

theorem emission_nonneg (K : ReversibleSemigroup) (t : ℝ≥0)
    (x : State) (a : Option State) : 0 ≤ emission K t x a := by
  cases a with
  | none => exact zero_le_one
  | some a => exact K.nonneg t x a

theorem emission_le_one (K : ReversibleSemigroup) (t : ℝ≥0)
    (x : State) (a : Option State) : emission K t x a ≤ 1 := by
  cases a with
  | none => exact le_rfl
  | some a => exact K.kernel_le_one t x a

theorem emission_mean (K : ReversibleSemigroup) (t : ℝ≥0) (a : Option State) :
    (∑ x, K.freq.prob x * emission K t x a) = singletonWeight K.freq a := by
  cases a with
  | none => simpa [emission, singletonWeight] using K.freq.total
  | some a => exact K.stationary t a

theorem pairEvidence_nonneg (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : 0 ≤ pairEvidence K s t a b :=
  Finset.sum_nonneg fun x _ => mul_nonneg (K.freq.nonneg x)
    (mul_nonneg (emission_nonneg K s x a) (emission_nonneg K t x b))

theorem pairEvidence_le_first (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : pairEvidence K s t a b ≤ singletonWeight K.freq a := by
  calc
    pairEvidence K s t a b ≤ ∑ x, K.freq.prob x * emission K s x a := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (K.freq.nonneg x)
      calc
        emission K s x a * emission K t x b ≤ emission K s x a * 1 :=
          mul_le_mul_of_nonneg_left (emission_le_one K t x b) (emission_nonneg K s x a)
        _ = emission K s x a := mul_one _
    _ = singletonWeight K.freq a := emission_mean K s a

theorem pairEvidence_swap (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : pairEvidence K s t a b = pairEvidence K t s b a := by
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm (emission K s x a) (emission K t x b)]

theorem pairEvidence_le_second (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : pairEvidence K s t a b ≤ singletonWeight K.freq b := by
  rw [pairEvidence_swap]
  exact pairEvidence_le_first K t s b a

theorem singletonWeight_le_one (π : Frequencies) (a : Option State) :
    singletonWeight π a ≤ 1 := by
  cases a with
  | none => exact le_rfl
  | some a => exact π.le_one a

theorem pairEvidence_le_one (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : pairEvidence K s t a b ≤ 1 :=
  (pairEvidence_le_first K s t a b).trans (singletonWeight_le_one K.freq a)

theorem pairWeight_nonneg (π : Frequencies) (a b : Option State) :
    0 ≤ pairWeight π a b := by
  cases a <;> cases b <;> simp only [pairWeight]
  · exact zero_le_one
  · exact π.nonneg _
  · exact π.nonneg _
  · split_ifs
    · exact π.nonneg _
    · exact harmonic_nonneg (π.nonneg _) (π.nonneg _)

theorem pairEvidence_le_weight (K : ReversibleSemigroup) (s t : ℝ≥0)
    (a b : Option State) : pairEvidence K s t a b ≤ pairWeight K.freq a b := by
  cases a with
  | none =>
    cases b with
    | none => exact pairEvidence_le_one K s t none none
    | some b => exact pairEvidence_le_second K s t none (some b)
  | some a =>
    cases b with
    | none => exact pairEvidence_le_first K s t (some a) none
    | some b =>
      by_cases hab : a = b
      · simpa only [pairWeight, if_pos hab, singletonWeight] using
          pairEvidence_le_first K s t (some a) (some b)
      · have hp := K.pair_marginal s t a b
        have hb := K.pair_bound (s + t) a b hab
        simpa only [pairEvidence, emission, pairWeight, if_neg hab, harmonic, mul_assoc,
          ← hp] using hb

theorem bridge_nonneg (K : ReversibleSemigroup) (t : ℝ≥0) (f g : State → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) : 0 ≤ bridge K t f g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (K.freq.nonneg x) (hf x))
    (Finset.sum_nonneg fun y _ => mul_nonneg (K.nonneg t x y) (hg y))

theorem bridge_le (K : ReversibleSemigroup) (t : ℝ≥0) (f g : State → ℝ) (B : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, g y ≤ B) :
    bridge K t f g ≤ B * (∑ x, K.freq.prob x * f x) := by
  have hstep (x : State) : (∑ y, K.kernel t x y * g y) ≤ B := by
    calc
      (∑ y, K.kernel t x y * g y) ≤ ∑ y, K.kernel t x y * B :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y) (K.nonneg t x y)
      _ = B := by rw [← Finset.sum_mul, K.row_sum, one_mul]
  calc
    bridge K t f g ≤ ∑ x, K.freq.prob x * f x * B :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hstep x) (mul_nonneg (K.freq.nonneg x) (hf x))
    _ = B * (∑ x, K.freq.prob x * f x) := by rw [← Finset.sum_mul, mul_comm]

theorem bridge_swap (K : ReversibleSemigroup) (t : ℝ≥0) (f g : State → ℝ) :
    bridge K t f g = bridge K t g f := by
  simp only [bridge, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  calc
    K.freq.prob x * f x * (K.kernel t x y * g y) =
        (K.freq.prob x * K.kernel t x y) * f x * g y := by ring
    _ = (K.freq.prob y * K.kernel t y x) * f x * g y := by rw [K.reversible]
    _ = K.freq.prob y * g y * (K.kernel t y x * f x) := by ring

theorem emission_product_le_one (K : ReversibleSemigroup) (s t : ℝ≥0)
    (x : State) (a b : Option State) : emission K s x a * emission K t x b ≤ 1 := by
  simpa using mul_le_mul (emission_le_one K s x a) (emission_le_one K t x b)
    (emission_nonneg K t x b) zero_le_one

theorem site_nonneg (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    0 ≤ site K l c :=
  bridge_nonneg K l.middle _ _
    (fun x => mul_nonneg (emission_nonneg K l.left₀ x (c 0))
      (emission_nonneg K l.left₂ x (c 2)))
    (fun y => mul_nonneg (emission_nonneg K l.right₁ y (c 1))
      (emission_nonneg K l.right₃ y (c 3)))

theorem site_le_pair (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    site K l c ≤ pairEvidence K l.left₀ l.left₂ (c 0) (c 2) := by
  simpa only [site, pairEvidence, one_mul] using bridge_le K l.middle
    (fun x => emission K l.left₀ x (c 0) * emission K l.left₂ x (c 2))
    (fun y => emission K l.right₁ y (c 1) * emission K l.right₃ y (c 3)) 1
    (fun x => mul_nonneg (emission_nonneg K l.left₀ x (c 0))
      (emission_nonneg K l.left₂ x (c 2)))
    (fun y => emission_product_le_one K l.right₁ l.right₃ y (c 1) (c 3))

theorem site_le_right_pair (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    site K l c ≤ pairEvidence K l.right₁ l.right₃ (c 1) (c 3) := by
  rw [site, bridge_swap]
  simpa only [pairEvidence, one_mul] using bridge_le K l.middle
    (fun y => emission K l.right₁ y (c 1) * emission K l.right₃ y (c 3))
    (fun x => emission K l.left₀ x (c 0) * emission K l.left₂ x (c 2)) 1
    (fun y => mul_nonneg (emission_nonneg K l.right₁ y (c 1))
      (emission_nonneg K l.right₃ y (c 3)))
    (fun x => emission_product_le_one K l.left₀ l.left₂ x (c 0) (c 2))

theorem site_le_one (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    site K l c ≤ 1 :=
  (site_le_pair K l c).trans (pairEvidence_le_one K l.left₀ l.left₂ (c 0) (c 2))

theorem site_le_weight (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column) :
    site K l c ≤ pairWeight K.freq (c 0) (c 2) :=
  (site_le_pair K l c).trans (pairEvidence_le_weight K l.left₀ l.left₂ (c 0) (c 2))

theorem site_le_singleton (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column)
    (i : Fin 4) (a : State) (hc : c i = some a) : site K l c ≤ K.freq.prob a := by
  have hs (j : Fin 4) : site K l c ≤ singletonWeight K.freq (c j) := by
    fin_cases j
    · exact (site_le_pair K l c).trans
        (pairEvidence_le_first K l.left₀ l.left₂ (c 0) (c 2))
    · exact (site_le_right_pair K l c).trans
        (pairEvidence_le_first K l.right₁ l.right₃ (c 1) (c 3))
    · exact (site_le_pair K l c).trans
        (pairEvidence_le_second K l.left₀ l.left₂ (c 0) (c 2))
    · exact (site_le_right_pair K l c).trans
        (pairEvidence_le_second K l.right₁ l.right₃ (c 1) (c 3))
  have hi := hs i
  rw [hc] at hi
  exact hi

theorem site_allgap (K : ReversibleSemigroup) (l : QuartetLengths) (c : Column)
    (h : ∀ i, c i = none) : site K l c = 1 := by
  simp only [site, bridge, h, emission, mul_one, K.row_sum, K.freq.total]

theorem kernel_offdiag_le_thirteen (K : ReversibleSemigroup)
    (h : ∀ a, 1 / 16 ≤ K.freq.prob a) (t : ℝ≥0) (a b : State) (hab : a ≠ b) :
    K.kernel t a b ≤ 13 / 14 := by
  apply (K.kernel_offdiag_le t a b hab).trans
  apply (div_le_iff₀ (add_pos (K.freq.positive a) (K.freq.positive b))).2
  have hmax := K.freq.le_thirteen h b
  have hmin := h a
  linarith

theorem unlike_cherry_bound (K : ReversibleSemigroup)
    (h : ∀ a, 1 / 16 ≤ K.freq.prob a) (s t : ℝ≥0)
    (x a b : State) (hab : a ≠ b) : K.kernel s x a * K.kernel t x b ≤ 13 / 14 := by
  by_cases hxa : x = a
  · have hxb : x ≠ b := by simpa only [hxa] using hab
    calc
      K.kernel s x a * K.kernel t x b ≤ 1 * K.kernel t x b :=
        mul_le_mul_of_nonneg_right (K.kernel_le_one s x a) (K.nonneg t x b)
      _ = K.kernel t x b := one_mul _
      _ ≤ 13 / 14 := kernel_offdiag_le_thirteen K h t x b hxb
  · calc
      K.kernel s x a * K.kernel t x b ≤ K.kernel s x a * 1 :=
        mul_le_mul_of_nonneg_left (K.kernel_le_one t x b) (K.nonneg s x a)
      _ = K.kernel s x a := mul_one _
      _ ≤ 13 / 14 := kernel_offdiag_le_thirteen K h s x a hxa

theorem full_site_bound (K : ReversibleSemigroup) (l : QuartetLengths)
    (h : ∀ a, 1 / 16 ≤ K.freq.prob a) (c : Column) (a b : State)
    (h₁ : c 1 = some a) (h₃ : c 3 = some b) (hab : a ≠ b) :
    site K l c ≤ (13 / 14) * pairWeight K.freq (c 0) (c 2) := by
  have hb : site K l c ≤ (13 / 14) * pairEvidence K l.left₀ l.left₂ (c 0) (c 2) := by
    apply bridge_le K l.middle _ _ (13 / 14)
    · intro x
      exact mul_nonneg (emission_nonneg K l.left₀ x (c 0))
        (emission_nonneg K l.left₂ x (c 2))
    · intro y
      simpa only [h₁, h₃, emission] using unlike_cherry_bound K h l.right₁ l.right₃ y a b hab
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pairEvidence_le_weight K l.left₀ l.left₂ (c 0) (c 2)) (by norm_num))

end GTRAlignment
