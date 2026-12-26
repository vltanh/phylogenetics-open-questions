import Mathlib

noncomputable section

namespace CircularValidation

open scoped BigOperators

abbrev Distance (n : ℕ) := Fin n → Fin n → ℝ
abbrev Chord (n : ℕ) := Fin n × Fin n
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

def isDissimilarity {n : ℕ} (d : Distance n) : Prop :=
  (∀ i j, d i j = d j i) ∧ ∀ i, d i i = 0

def inOrder {n : ℕ} (σ : Order n) (d : Distance n) : Distance n :=
  fun i j => d (σ i) (σ j)

def within {n : ℕ} (ε : ℝ) (d d' : Distance n) : Prop :=
  ∀ i j, |d i j - d' i j| ≤ ε

def chords (n : ℕ) : Finset (Chord n) :=
  Finset.univ.filter fun p => p.1 < p.2

def after {n : ℕ} (a : Fin n) : Fin n :=
  ⟨(a.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

def splitDistance {n : ℕ} (p : Chord n) (x y : Fin n) : ℝ :=
  if (p.1 < x ∧ x ≤ p.2) ↔ (p.1 < y ∧ y ≤ p.2) then 0 else 1

def coefficient {n : ℕ} (d : Distance n) (p : Chord n) : ℝ :=
  let (i, j) := p
  (d i j + d (after i) (after j) - d i (after j) - d (after i) j) / 2

def reconstruct {n : ℕ} (w : Chord n → ℝ) : Distance n :=
  fun x y => ∑ p ∈ chords n, w p * splitDistance p x y

def circular {n : ℕ} (d : Distance n) : Prop :=
  ∃ w : Chord n → ℝ, (∀ p ∈ chords n, 0 ≤ w p) ∧ reconstruct w = d

def crossing {n : ℕ} (p q : Chord n) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨
  (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

structure Quartet (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  e : Fin n

def Quartet.distinct {n : ℕ} (q : Quartet n) : Prop :=
  [q.a, q.b, q.c, q.e].Nodup

def witness {n : ℕ} (p q : Chord n) : Quartet n :=
  if p.1 < q.1 then ⟨after p.1, after q.1, after p.2, after q.2⟩
  else ⟨after q.1, after p.1, after q.2, after p.2⟩

def gap {n : ℕ} (d : Distance n) (q : Quartet n) : ℝ :=
  let x := d q.a q.b + d q.c q.e
  let y := d q.a q.c + d q.b q.e
  let z := d q.a q.e + d q.b q.c
  max x (max y z) - max (min x y) (max (min x z) (min y z))

def fourPoint {n : ℕ} (d : Distance n) : Prop :=
  ∀ q : Quartet n, q.distinct → gap d q = 0

def strongestPair {n : ℕ} (w : Chord n → ℝ) (p q : Chord n) : Prop :=
  p ∈ chords n ∧ q ∈ chords n ∧ crossing p q ∧
  ∀ u ∈ chords n, ∀ v ∈ chords n, crossing u v → min (w u) (w v) ≤ min (w p) (w q)

def rejectsOrder {n : ℕ} (ε : ℝ) (d : Distance n) : Prop :=
  ∃ p ∈ chords n, coefficient d p < -2 * ε

def reportsError {n : ℕ} (ε : ℝ) (d observed : Distance n) (q : Quartet n) : Prop :=
  (∃ p ∈ chords n, 2 * ε < |coefficient observed p - coefficient d p|) ∨
    (circular d ∧ rejectsOrder ε observed) ∨
    (fourPoint d ∧ q.distinct ∧ 4 * ε < gap observed q)

def misorderedTree : Distance 5 :=
  let reordered : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]
  fun i j => (if i = j then 0 else 2) +
    2 * splitDistance (0, 2) (reordered i) (reordered j) +
    3 * splitDistance (0, 3) (reordered i) (reordered j)

theorem circular_coordinates {n : ℕ} (d : Distance n) (hd : isDissimilarity d) :
    reconstruct (coefficient d) = d ∧
      (∀ w : Chord n → ℝ, reconstruct w = d →
        ∀ p ∈ chords n, coefficient d p = w p) ∧
      (circular d ↔ ∀ p ∈ chords n, 0 ≤ coefficient d p) := by
  sorry

theorem coordinate_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (σ : Order n) (p : Chord n) :
    |coefficient (inOrder σ observed) p - coefficient (inOrder σ d) p| ≤ 2 * ε := by
  sorry

theorem crossing_quartet_lower_bound {n : ℕ} (d : Distance n) (hc : circular d)
    (p q : Chord n) (hp : p ∈ chords n) (hq : q ∈ chords n) (hx : crossing p q) :
    (witness p q).distinct ∧
      2 * min (coefficient d p) (coefficient d q) ≤ gap d (witness p q) := by
  sorry

theorem quartet_gap_error {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (q : Quartet n) :
    |gap observed q - gap d q| ≤ 4 * ε := by
  sorry

theorem strongest_pair_exists {n : ℕ} (hn : 4 ≤ n) (w : Chord n → ℝ) :
    ∃ p q : Chord n, strongestPair w p q := by
  sorry

theorem selected_order_joint_soundness {n : ℕ} (d observed : Distance n)
    (ε : ℝ) (h : within ε observed d) (σ : Order n) (q : Quartet n) :
    ¬ reportsError ε (inOrder σ d) (inOrder σ observed) q := by
  sorry

theorem selected_order_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (d : Distance n) (observed : Ω → Distance n) (σ : Ω → Order n)
    (picked : Ω → Quartet n) (ε : ℝ) (α : ENNReal)
    (hconf : μ {ω | ¬ within ε (observed ω) d} ≤ α) :
    μ {ω | reportsError ε (inOrder (σ ω) d) (inOrder (σ ω) (observed ω)) (picked ω)} ≤ α := by
  sorry

theorem selected_order_power {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (hc : circular d) (p q u v : Chord n)
    (hbest : strongestPair (coefficient observed) p q)
    (hu : u ∈ chords n) (hv : v ∈ chords n) (hx : crossing u v)
    (hmargin : 8 * ε < min (coefficient d u) (coefficient d v)) :
    4 * ε < gap observed (witness p q) := by
  sorry

theorem stable_circular_order {n : ℕ} {History : Type} [Fintype History]
    (d : Distance n) (decisionRegion : History → Set (Distance n))
    (order : History → Order n)
    (hclosed : ∀ h, IsClosed (decisionRegion h))
    (hcorrect : ∀ h, d ∈ decisionRegion h → circular (inOrder (order h) d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ h,
      observed ∈ decisionRegion h → circular (inOrder (order h) d) := by
  sorry

theorem circular_consistency_radius {n : ℕ} (hn : 4 ≤ n)
    (d : Distance n) (hnotTree : ¬ fourPoint d)
    (hc : ∃ σ : Order n, circular (inOrder σ d)) :
    ∃ ε > 0, ∀ observed, within ε observed d → ∀ σ : Order n,
      circular (inOrder σ d) → ∀ p q,
      strongestPair (coefficient (inOrder σ observed)) p q →
      4 * ε < gap (inOrder σ observed) (witness p q) := by
  sorry

theorem wrong_order_example :
    fourPoint misorderedTree ∧ coefficient misorderedTree (0, 2) = 3 ∧
      coefficient misorderedTree (1, 3) = 2 ∧ coefficient misorderedTree (0, 3) < 0 ∧
      gap misorderedTree (witness (0, 2) (1, 3)) = 0 := by
  sorry

end CircularValidation
