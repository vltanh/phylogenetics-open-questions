import NonnegativeOLS.Main
open scoped BigOperators
namespace NonnegativeOLSChallenge

def Row {ι : Type*} (P Z : Finset ι) (R : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ P, R i j) + ∑ j ∈ Z, R i j

structure Block (ι : Type*) [DecidableEq ι] where
  pos : Finset ι
  zero : Finset ι
  disjoint : Disjoint pos zero
  size : ι → ℝ
  R : ι → ι → ℝ
  size_nonneg : ∀ i ∈ pos, 0 ≤ size i
  symm : ∀ i j, R i j = R j i
  diag : ∀ i, R i i = 0
  row_nonpos : ∀ i ∈ pos ∪ zero, Row pos zero R i ≤ 0
  positive_row : ∀ i ∈ pos, Row pos zero R i = 0
  pair_bound : ∀ i ∈ pos ∪ zero, ∀ j ∈ pos ∪ zero, i ≠ j →
    Row pos zero R i + Row pos zero R j ≤ 2 * R i j
  zero_nonneg : ∀ i ∈ zero, ∀ j ∈ zero, 0 ≤ R i j
  triangle : ∀ z ∈ zero, ∀ p ∈ pos, ∀ q ∈ pos, p ≠ q →
    R p q ≤ size q * R z p + size p * R z q

def inner {κ : Type*} [Fintype κ] (r c : κ → ℝ) : ℝ := ∑ k, r k * c k
def predict {κ ε : Type*} [Fintype ε] (c : ε → κ → ℝ) (w : ε → ℝ) (k : κ) : ℝ :=
  ∑ e, w e * c e k
def loss {κ : Type*} [Fintype κ] (d t : κ → ℝ) : ℝ := ∑ k, (d k - t k)^2

def Witness {ι : Type*} [DecidableEq ι] (g : ℝ) : Prop :=
  g = 0 ∨ ∃ (b : Block ι) (A B : Finset ι),
    A ⊆ b.pos ∪ b.zero ∧ B ⊆ b.pos ∪ b.zero ∧
    g = ∑ i ∈ A, ∑ j ∈ B, b.R i j

def tripleLoss (a b c : ℝ) : ℝ :=
  (1-a-b)^2 + (1-a-c)^2 + (3-b-c)^2

noncomputable def quartetLoss (a b c d e f : ℝ) : ℝ :=
  (2-a)^2 + (2-b)^2 + (3/2-c)^2 + (3/2-d)^2 + (3/2-e)^2 + (3/2-f)^2


theorem block_zero {ι : Type*} [DecidableEq ι] (b : Block ι) :
    ∀ i ∈ b.pos ∪ b.zero, ∀ j ∈ b.pos ∪ b.zero, b.R i j = 0 := by
  exact NonnegativeOLS.block_zero ⟨b.pos, b.zero, b.disjoint, b.size, b.R, b.size_nonneg, b.symm, b.diag, b.row_nonpos, b.positive_row, b.pair_bound, b.zero_nonneg, b.triangle⟩

theorem one_sided (a b ε : ℝ) (hb : 0 ≤ b) (he : 0 < ε)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ ε → 0 ≤ b*t^2-2*a*t) : a ≤ 0 := by
  exact NonnegativeOLS.one_sided a b ε hb he h

theorem orthogonal_min {κ ε : Type*} [Fintype κ] [Fintype ε]
    (d : κ → ℝ) (c : ε → κ → ℝ) (w v : ε → ℝ)
    (h : ∀ e, inner (fun k => d k - predict c w k) (c e) = 0) :
    loss d (predict c w) ≤ loss d (predict c v) := by
  exact NonnegativeOLS.orthogonal_min d c w v h

theorem refinement_ols {ι κ ε : Type*} [DecidableEq ι] [Fintype κ] [Fintype ε]
    (d : κ → ℝ) (c : ε → κ → ℝ) (w v : ε → ℝ)
    (h : ∀ e, Witness (ι := ι) (inner (fun k => d k - predict c w k) (c e))) :
    loss d (predict c w) ≤ loss d (predict c v) := by
  apply orthogonal_min
  intro e
  rcases h e with hz | ⟨b,A,B,hA,hB,he⟩
  · exact hz
  · rw [he]
    exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => block_zero b i (hA hi) j (hB hj)))

theorem strict_obstruction {ι : Type*} [DecidableEq ι] (b : Block ι)
    (i j z : ι) (hi : i ∈ b.pos ∪ b.zero) (hj : j ∈ b.pos ∪ b.zero)
    (hz : z ∈ b.pos ∪ b.zero)
    (h : b.R i j < b.size j*b.R z i + b.size i*b.R z j) : False := by
  rw [block_zero b i hi j hj, block_zero b z hz i hi, block_zero b z hz j hj] at h
  simp at h

theorem triple_negative (a b c : ℝ)
    (h : tripleLoss a b c ≤ tripleLoss (-1/2) (3/2) (3/2)) : a = -1/2 := by
  exact NonnegativeOLS.triple_negative a b c h

theorem quartet_gap (a b c d e f : ℝ) (h : a+b ≤ max (c+d) (e+f)) :
    1/4 ≤ quartetLoss a b c d e f := by
  exact NonnegativeOLS.quartet_gap a b c d e f h

theorem quartet_attained :
    quartetLoss (7/4) (7/4) (3/2) (3/2) (7/4) (7/4) = 1/4 := by
  exact NonnegativeOLS.quartet_attained

end NonnegativeOLSChallenge
