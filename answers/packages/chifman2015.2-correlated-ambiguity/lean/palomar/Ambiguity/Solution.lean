import Ambiguity.Main

noncomputable section

namespace AmbiguityChallenge
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

abbrev Pattern (α : Type*) := Fin 4 → α
abbrev Pair (α : Type*) := α × α
abbrev Law (α : Type*) := Pattern α → ℝ

def Probability {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def Stochastic {X Y : Type*} [Fintype Y] (K : Matrix Y X ℝ) : Prop :=
  (∀ y x, 0 ≤ K y x) ∧ ∀ x, ∑ y, K y x = 1

def applyKernel {X Y : Type*} [Fintype X] (K : Matrix Y X ℝ) (p : X → ℝ) : Y → ℝ :=
  K.mulVec p

def l1dist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := ∑ x, |p x - q x|

def productKernel {I α : Type*} [Fintype I] (M : I → Matrix α α ℝ) :
    Matrix (I → α) (I → α) ℝ := fun y x => ∏ i, M i (y i) (x i)

def seedMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  fun i _ => if i = u then 1 else 0

def codeVector {α : Type*} [DecidableEq α] (S : Finset α) (y : α) : ℝ :=
  if y ∈ S then 1/(S.card : ℝ) else 0

/-- The fractional vector assigned to the unordered set {x,u}. -/
def ambiguityMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (1 + seedMatrix u)

def inverseMatrix {α : Type*} [DecidableEq α] (u : α) : Matrix α α ℝ :=
  (2 : ℝ) • (1 : Matrix α α ℝ) - seedMatrix u

def seeds {α : Type*} (u v : α) : Fin 4 → α := ![u,v,u,v]

def uniform {α : Type*} [Fintype α] : Law α :=
  fun _ => 1 / (Fintype.card α : ℝ) ^ 4

def pooled {α : Type*} [Fintype α] [DecidableEq α] (p : Law α) : Law α :=
  fun y => ∑ u, ∑ v, (1 / (Fintype.card α : ℝ)^2) *
    applyKernel (productKernel fun i => ambiguityMatrix (seeds u v i)) p y

def basePair {α : Type*} [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  fun i j => ((if i = j then (Fintype.card α : ℝ) else 0) + 3) /
    (4 * (Fintype.card α : ℝ)^2)

def inversePair {α : Type*} [Fintype α] [DecidableEq α] : Matrix α α ℝ :=
  fun i j => (if i = j then 4 * (Fintype.card α : ℝ) else 0) - 3

def baseWitness {α : Type*} [Fintype α] [DecidableEq α] : Law α :=
  fun x => basePair (x 0) (x 2) * basePair (x 1) (x 3)

def inverseBound (α : Type*) [Fintype α] : ℝ :=
  (Fintype.card α : ℝ)^2 * (16 * (Fintype.card α : ℝ) - 15)

def pairing0 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun x := ((x 0,x 1),(x 2,x 3))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

def pairing1 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.2.1,x.1.2,x.2.2]
  invFun x := ((x 0,x 2),(x 1,x 3))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

/-- Columns are ordered (3,2); this only permutes the usual 14|23 columns. -/
def pairing2 (α : Type*) : (Pair α × Pair α) ≃ Pattern α where
  toFun x := ![x.1.1,x.2.2,x.2.1,x.1.2]
  invFun x := ((x 0,x 3),(x 2,x 1))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by intro x; funext i; fin_cases i <;> rfl

def flat {α : Type*} (e : (Pair α × Pair α) ≃ Pattern α) (p : Law α) :
    Matrix (Pair α) (Pair α) ℝ := fun i j => p (e (i,j))

def rankScore {X : Type*} [Fintype X] (r : ℕ) (A : Matrix X X ℝ) : ℝ :=
  Metric.infDist A {B : Matrix X X ℝ | B.rank ≤ r}

def jc {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) : Matrix α α ℝ :=
  fun y x => (if y = x then a else 0) + (1-a)/(Fintype.card α : ℝ)

def terminal {α : Type*} [Fintype α] [DecidableEq α] (a : ℝ) (p : Law α) : Law α :=
  applyKernel (productKernel fun _ : Fin 4 => jc a) p


theorem terminal_misranking {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : Law α) (hp : Probability p) (r : ℕ) (hr1 : 1≤r)
    (hr2 : r<(Fintype.card α)^2) {a : ℝ} (ha0 : 0<a) (ha1 : a≤1)
    (ha : 16*inverseBound α*a < 1) :
    rankScore r (flat (pairing1 α) (pooled (terminal a p))) <
      rankScore r (flat (pairing0 α) (pooled (terminal a p))) ∧
    rankScore r (flat (pairing1 α) (pooled (terminal a p))) <
      rankScore r (flat (pairing2 α) (pooled (terminal a p))) := by
  exact Ambiguity.terminal_misranking p hp r hr1 hr2 ha0 ha1 ha

theorem ambiguity_inverse {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    inverseMatrix u * ambiguityMatrix u = 1 ∧
      ambiguityMatrix u * inverseMatrix u = 1 := by
  exact Ambiguity.ambiguity_inverse u

theorem recover_pattern {α : Type*} [Fintype α] [DecidableEq α]
    (u : Fin 4 → α) (x : Pattern α) :
    applyKernel (productKernel fun i => inverseMatrix (u i))
      (fun y => ∏ i, ambiguityMatrix (u i) (y i) (x i)) =
      fun y => if y=x then 1 else 0 := by
  exact Ambiguity.recover_pattern u x

theorem empirical_exact_correction {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (u : Fin n → Fin 4 → α) (x : Fin n → Pattern α) :
    (fun y => (∑ t, applyKernel (productKernel fun i => inverseMatrix (u t i))
      (fun z => ∏ i, ambiguityMatrix (u t i) (z i) (x t i)) y) / n) =
      fun y => (∑ t, if y=x t then (1 : ℝ) else 0) / n := by
  exact Ambiguity.empirical_exact_correction u x

theorem pooled_uniform {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    pooled (uniform : Law α) = baseWitness := by
  exact Ambiguity.pooled_uniform (α := α)

theorem witness_flattenings {α : Type*} [Fintype α] [DecidableEq α] :
    flat (pairing0 α) (baseWitness : Law α) = basePair ⊗ₖ basePair ∧
    flat (pairing1 α) (baseWitness : Law α) =
      Matrix.vecMulVec (fun ij => basePair ij.1 ij.2) (fun ij => basePair ij.1 ij.2) ∧
    flat (pairing2 α) (baseWitness : Law α) = basePair ⊗ₖ basePair := by
  exact Ambiguity.witness_flattenings (α := α)

theorem inverse_witness_mul {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (inversePair ⊗ₖ inversePair : Matrix (Pair α) (Pair α) ℝ) *
      (basePair ⊗ₖ basePair) = 1 ∧
    (basePair ⊗ₖ basePair : Matrix (Pair α) (Pair α) ℝ) *
      (inversePair ⊗ₖ inversePair) = 1 := by
  exact Ambiguity.inverse_witness_mul (α := α)

theorem inverse_witness_norm {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    ‖(inversePair ⊗ₖ inversePair : Matrix (Pair α) (Pair α) ℝ)‖ = inverseBound α := by
  exact Ambiguity.inverse_witness_norm (α := α)

theorem deficient_rank_gap {X : Type*} [Fintype X] [DecidableEq X]
    (A V B : Matrix X X ℝ) (hVA : V*A=1) (hAV : A*V=1)
    (L : ℝ) (hL : 0<L) (hV : ‖V‖ ≤ L) (hB : B.rank < Fintype.card X) :
    1/L ≤ ‖A-B‖ := by
  exact Ambiguity.deficient_rank_gap A V B hVA hAV L hL hV hB

theorem base_score_gap {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (r : ℕ) (hr : r < (Fintype.card α)^2) :
    1 / inverseBound α ≤ rankScore r
      (basePair ⊗ₖ basePair : Matrix (Pair α) (Pair α) ℝ) := by
  exact Ambiguity.base_score_gap (α := α) r hr

theorem strict_score_comparison {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (q : Law α) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < (Fintype.card α)^2)
    (hclose : l1dist q baseWitness < 1/(2*inverseBound α)) :
    rankScore r (flat (pairing1 α) q) < rankScore r (flat (pairing0 α) q) ∧
    rankScore r (flat (pairing1 α) q) < rankScore r (flat (pairing2 α) q) := by
  exact Ambiguity.strict_score_comparison q r hr1 hr2 hclose

theorem stochastic_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    {K : Matrix Y X ℝ} (hK : Stochastic K) (p q : X → ℝ) :
    l1dist (applyKernel K p) (applyKernel K q) ≤ l1dist p q := by
  exact Ambiguity.stochastic_contraction hK p q

theorem pooled_contraction {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p q : Law α) : l1dist (pooled p) (pooled q) ≤ l1dist p q := by
  exact Ambiguity.pooled_contraction p q

theorem terminal_uniform_bound {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : Law α) (hp : Probability p) {a : ℝ} (ha0 : 0≤a) (ha1 : a≤1) :
    Probability (terminal a p) ∧ l1dist (terminal a p) uniform ≤ 8*a := by
  exact Ambiguity.terminal_uniform_bound p hp ha0 ha1

theorem product_inverse {I α : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] (M N : I → Matrix α α ℝ)
    (h : ∀ i, N i * M i = 1) :
    productKernel N * productKernel M = 1 := by
  exact Ambiguity.product_inverse M N h

theorem correct_mixture {D X : Type*} [Fintype D] [Fintype X] [DecidableEq X]
    (w : D → ℝ) (p : D → X → ℝ) (K R : D → Matrix X X ℝ)
    (h : ∀ d, R d * K d = 1) :
    (fun x => ∑ d, w d * applyKernel (R d) (applyKernel (K d) (p d)) x) =
      fun x => ∑ d, w d * p d x := by
  exact Ambiguity.correct_mixture w p K R h

theorem correction_error_bound {D X : Type*} [Fintype D] [Fintype X] [DecidableEq X]
    (w : D → ℝ) (p q : D → X → ℝ) (K R : D → Matrix X X ℝ) (L : D → ℝ)
    (hInv : ∀ d, R d*K d=1) (hL : ∀ d x, ∑ y, |R d y x| ≤ L d) :
    l1dist (fun x => ∑ d, w d*applyKernel (R d) (q d) x)
      (fun x => ∑ d, w d*p d x) ≤
        ∑ d, |w d| * L d*l1dist (q d) (applyKernel (K d) (p d)) := by
  exact Ambiguity.correction_error_bound w p q K R L hInv hL

end AmbiguityChallenge
