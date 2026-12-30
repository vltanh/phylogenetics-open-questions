import Mathlib

namespace ShortEdgeChallenge

open Finset

noncomputable section

structure Law (A : Type*) [Fintype A] where
  weight : A → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

def Law.pure {A : Type*} [Fintype A] [DecidableEq A] (a : A) : Law A where
  weight b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  total := by simp

def Law.bind {A B : Type*} [Fintype A] [Fintype B]
    (P : Law A) (F : A → Law B) : Law B where
  weight b := ∑ a, P.weight a * (F a).weight b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (P.nonneg a) ((F a).nonneg b)
  total := by
    rw [sum_comm]
    simp_rw [← mul_sum, Law.total, mul_one]
    exact P.total

def expectation {A : Type*} [Fintype A] (P : Law A) (f : A → ℝ) : ℝ :=
  ∑ a, P.weight a * f a

def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

def probability {A : Type*} [Fintype A] (P : Law A) (E : A → Prop) : ℝ :=
  expectation P fun a => indicator (E a)

def fitch {A : Type*} [DecidableEq A] (S T : Finset A) : Finset A :=
  if S ∩ T = ∅ then S ∪ T else S ∩ T

def failureIndicator {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  indicator (S ≠ {s})

def exclusionIndicator {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  indicator (s ∉ S)

def failure {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (failureIndicator s)

def exclusion {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (exclusionIndicator s)

def uniformReward {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  if s ∈ S then 1 / (S.card : ℝ) else 0

def accuracy {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (uniformReward s)

abbrev Kernel (A : Type*) [Fintype A] := A → Law A

def binaryChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Kernel Bool :=
  fun a => {
    weight := fun b => if b = a then 1 - p else p
    nonneg := by intro b; split_ifs <;> linarith
    total := by cases a <;> simp [Fintype.sum_bool] <;> ring }

def edgeLaw {A : Type*} [Fintype A] [DecidableEq A]
    (K : Kernel A) (P : A → Law (Finset A)) (s : A) : Law (Finset A) :=
  (K s).bind P

def mergeLaw {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Law (Finset A)) : Law (Finset A) :=
  P.bind fun S => Q.bind fun T => Law.pure (fitch S T)

inductive Tree (A : Type*) [Fintype A] where
  | leaf
  | fork (leftChannel rightChannel : Kernel A) (left right : Tree A)

def rootLaw {A : Type*} [Fintype A] [DecidableEq A] :
    Tree A → A → Law (Finset A)
  | .leaf, s => Law.pure {s}
  | .fork K L T U, s => mergeLaw (edgeLaw K (rootLaw T) s) (edgeLaw L (rootLaw U) s)

def ChannelBound {A : Type*} [Fintype A] (p : ℝ) (K : Kernel A) : Prop :=
  ∀ s, 1 - (K s).weight s ≤ p

def SmallEdges {A : Type*} [Fintype A] (p : ℝ) : Tree A → Prop
  | .leaf => True
  | .fork K L T U => ChannelBound p K ∧ ChannelBound p L ∧ SmallEdges p T ∧ SmallEdges p U

def transported (p x : ℝ) : ℝ := p + (1 - p) * x

def mergeFailure (d₁ c₁ d₂ c₂ : ℝ) : ℝ :=
  c₁ * (1 - d₂) + (1 - d₁) * c₂ + d₁ * d₂

def mergeExclusion (d₁ c₁ d₂ c₂ : ℝ) : ℝ :=
  c₁ * d₂ + d₁ * c₂ - c₁ * c₂

def Barrier (p d c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
  mergeFailure (transported p d) (transported p c)
    (transported p d) (transported p c) ≤ d ∧
  mergeExclusion (transported p d) (transported p c)
    (transported p d) (transported p c) ≤ c

def poissonChange (r : ℕ) (ℓ : ℝ) : ℝ :=
  ((r : ℝ) - 1) / r * (1 - Real.exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ))

def PoissonChannel {A : Type*} [Fintype A] [DecidableEq A]
    (ℓ : ℝ) (K : Kernel A) : Prop :=
  ∀ s t, (K s).weight t =
    if t = s then 1 - poissonChange (Fintype.card A) ℓ
    else poissonChange (Fintype.card A) ℓ / ((Fintype.card A : ℝ) - 1)

def PoissonEdges {A : Type*} [Fintype A] [DecidableEq A]
    (ℓplus : ℝ) : Tree A → Prop
  | .leaf => True
  | .fork K L T U =>
      (∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ ℓplus ∧ PoissonChannel ℓ K) ∧
      (∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ ℓplus ∧ PoissonChannel ℓ L) ∧
      PoissonEdges ℓplus T ∧ PoissonEdges ℓplus U

end


open Finset
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem paper_transport_failure (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d : ℝ} (hK : ChannelBound p K) (hd : d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d) :
    failure (edgeLaw K P s) s ≤ transported p d := by
  sorry

theorem paper_transport_exclusion (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p c : ℝ} (hK : ChannelBound p K) (hc : c ≤ 1)
    (hP : ∀ t, exclusion (P t) t ≤ c) :
    exclusion (edgeLaw K P s) s ≤ transported p c := by
  sorry

theorem paper_merge_bounds (P Q : Law (Finset A)) (s : A) :
    failure (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) ∧
    exclusion (mergeLaw P Q) s ≤
      mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  sorry

theorem paper_merge_monotone {d₁ c₁ d₂ c₂ d c : ℝ}
    (h₁ : 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 1)
    (hd₁ : d₁ ≤ d) (hc₁ : c₁ ≤ c) (hd₂ : d₂ ≤ d) (hc₂ : c₂ ≤ c)
    (h : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    mergeFailure d₁ c₁ d₂ c₂ ≤ mergeFailure d c d c ∧
    mergeExclusion d₁ c₁ d₂ c₂ ≤ mergeExclusion d c d c := by
  sorry

theorem paper_barrier (T : Tree A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : Barrier p d c) (hT : SmallEdges p T) :
    ∀ s, failure (rootLaw T s) s ≤ d ∧ exclusion (rootLaw T s) s ≤ c := by
  sorry

theorem paper_numeric_certificate {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    Barrier p (4 * p) (14 * p ^ 2) ∧
    mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
      (transported p (4 * p)) (transported p (14 * p ^ 2)) ≤ 2 * p + 43 * p ^ 2 := by
  sorry

theorem paper_uniform_errors (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 4 * p ∧ exclusion (rootLaw T s) s ≤ 14 * p ^ 2 := by
  sorry

theorem paper_refined_failure (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 2 * p + 43 * p ^ 2 := by
  sorry

theorem paper_uniform_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_arbitrary_tie_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) (R : Finset A → Law A)
    (hR : (R {s}).weight s = 1) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      expectation (rootLaw T s) (fun S => (R S).weight s) := by
  sorry

theorem paper_poisson_edge {r : ℕ} (hr : 2 ≤ r) (ℓ : ℝ) :
    poissonChange r ℓ ≤ ℓ := by
  sorry

theorem paper_poisson_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (2 * ℓplus + 43 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_poisson_global_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - 16 * ℓplus ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_cherry_failure (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s = 2 * p - p ^ 2 := by
  sorry

theorem paper_optimal_linear (a ε : ℝ) (ha : a < 2) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < failure (rootLaw T false) false := by
  sorry

theorem paper_unambiguous_accuracy (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      probability (rootLaw T s) (fun S => S = {s}) := by
  sorry

theorem paper_ordinary_refined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - p - 52 * p ^ 2 ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_ordinary_combined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (p + 52 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_poisson_ordinary (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16)
    (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (ℓplus + 52 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  sorry

theorem paper_cherry_ordinary (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s = 1 - p := by
  sorry

theorem paper_optimal_ordinary (a ε : ℝ) (ha : a < 1) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < 1 - accuracy (rootLaw T false) false := by
  sorry

end

end ShortEdgeChallenge
