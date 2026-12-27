module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Finset

namespace QuartetReplicationChallenge

noncomputable def energy {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (x ω) ^ 2

noncomputable def mean {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * x ω

noncomputable def totalWeight {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, w i

noncomputable def weightSquares {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, (w i) ^ 2

noncomputable def weightedScore {I Ω : Type*} [finiteI : Fintype I]
    (w : I → ℝ) (x : I → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * x i ω

noncomputable def mixtureMass {K Ω : Type*} (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) :
    Sum K Ω → ℝ
  | .inl k => r * p k
  | .inr ω => (1 - r) * q ω

def mixtureScore {I K Ω : Type*} (f : K → ℝ) (x : I → Ω → ℝ) (i : I) :
    Sum K Ω → ℝ
  | .inl k => f k
  | .inr ω => x i ω

/-- The exponential moment contributed by holding times at 3,...,n+2 lineages. -/
noncomputable def kingmanMGF : ℕ → ℝ
  | 0 => 1
  | n + 1 => kingmanMGF n *
      (((n : ℝ) + 3) * ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 4)))

noncomputable def stemSuccess (b : Fin 4 → ℝ) : ℝ := ∏ i, (1 - b i)

def quartet (m : ℕ) (j : Fin m) : Finset (Fin 4 × Fin m) :=
  Finset.univ ×ˢ {j}

inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | branch : BTree α → BTree α → BTree α
deriving DecidableEq

def BTree.map {α β : Type*} (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.map f) (r.map f)

def BTree.graft {α β : Type*} (g : α → BTree β) : BTree α → BTree β
  | .leaf a => g a
  | .branch l r => .branch (l.graft g) (r.graft g)

def joinTrees {α : Type*} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.branch l r)

def BTree.prune {α : Type*} (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .branch l r => joinTrees (l.prune keep) (r.prune keep)

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

theorem energy_nonneg (p x : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ energy p x := by
  sorry

theorem weighted_square_le (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (x i) ^ 2 := by
  sorry

theorem weighted_gap_identity (w x : I → ℝ) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * ((∑ i, w i) * (∑ i, w i * (x i) ^ 2) - (∑ i, w i * x i) ^ 2) := by
  sorry

theorem weighted_square_lt (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : I) (hi : 0 < w i) (hj : 0 < w j) (hne : x i ≠ x j) :
    (∑ k, w k * x k) ^ 2 < (∑ k, w k) * ∑ k, w k * (x k) ^ 2 := by
  sorry

theorem weighted_energy_le (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) :
    energy p (weightedScore w x) ≤ (totalWeight w) ^ 2 * v := by
  sorry

theorem weighted_energy_lt (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) (ω₀ : Ω) (i j : I)
    (hp₀ : 0 < p ω₀) (hi : 0 < w i) (hj : 0 < w j)
    (hne : x i ω₀ ≠ x j ω₀) :
    energy p (weightedScore w x) < (totalWeight w) ^ 2 * v := by
  sorry

theorem weighted_mean (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ)
    (hx : ∀ i, mean p (x i) = 0) : mean p (weightedScore w x) = 0 := by
  sorry

theorem mixture_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) :
    energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) =
      r * (totalWeight w) ^ 2 * energy p f +
        (1 - r) * energy q (weightedScore w x) := by
  sorry

theorem mixture_lower (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hq : ∀ ω, 0 ≤ q ω) :
    r * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  sorry

theorem uniform_near_maximum (r ε : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hε : 1 - ε ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  sorry

theorem equal_weight_ratio (m : ℕ) (hm : 0 < m) :
    (totalWeight (fun _ : Fin m => (1 : ℝ))) ^ 2 /
      weightSquares (fun _ : Fin m => (1 : ℝ)) = m := by
  sorry

theorem inflation_bounds (A W S v r : ℝ) (hv : 0 < v) (hS : 0 < S)
    (hl : r * W ^ 2 * v ≤ A) (hu : A ≤ W ^ 2 * v) :
    r * (W ^ 2 / S) ≤ A / (v * S) ∧ A / (v * S) ≤ W ^ 2 / S := by
  sorry

theorem kingmanMGF_closed (n : ℕ) : kingmanMGF n = 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  sorry

theorem kingmanMGF_lt_three (n : ℕ) : kingmanMGF n < 3 := by
  sorry

theorem kingmanMGF_nonneg (n : ℕ) : 0 ≤ kingmanMGF n := by
  sorry

theorem conditional_survival_bound (s T : ℝ) :
    min 1 (Real.exp (s - T)) ≤ Real.exp (-T) * Real.exp s := by
  sorry

theorem finite_stem_tail (n : ℕ) (T b : ℝ)
    (hb : b ≤ Real.exp (-T) * kingmanMGF n) : b ≤ 3 * Real.exp (-T) := by
  sorry

theorem four_stems (b : Fin 4 → ℝ) (T r : ℝ)
    (hb : ∀ i, b i ≤ 3 * Real.exp (-T)) (hr : 1 - ∑ i, b i ≤ r) :
    1 - 12 * Real.exp (-T) ≤ r := by
  sorry

theorem explicit_stem_length (ε : ℝ) (hε : 0 < ε) :
    12 * Real.exp (-Real.log (12 / ε)) = ε := by
  sorry

theorem quartet_card (m : ℕ) (j : Fin m) : (quartet m j).card = 4 := by
  sorry

theorem quartet_disjoint (m : ℕ) (j k : Fin m) (hjk : j ≠ k) :
    Disjoint (quartet m j) (quartet m k) := by
  sorry

theorem prune_graft {α β : Type*} (t : BTree α) (g : α → BTree β)
    (keep : β → Bool) (select : α → β)
    (hg : ∀ a, (g a).prune keep = some (.leaf (select a))) :
    (t.graft g).prune keep = some (t.map select) := by
  sorry

theorem product_success_lower {J : Type*} (s : Finset J) (b : J → ℝ)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    1 - ∑ j ∈ s, b j ≤ ∏ j ∈ s, (1 - b j) := by
  sorry

theorem stemSuccess_bounds (b : Fin 4 → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb1 : ∀ i, b i ≤ 1) :
    0 ≤ stemSuccess b ∧ stemSuccess b ≤ 1 ∧ 1 - ∑ i, b i ≤ stemSuccess b := by
  sorry

theorem four_stem_weighted_bounds (b : Fin 4 → ℝ) (n : Fin 4 → ℕ) (T : ℝ)
    (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ) (f : K → ℝ) (x : I → Ω → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hbt : ∀ i, b i ≤ Real.exp (-T) * kingmanMGF (n i))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy q (x i) = energy p f) :
    (1 - 12 * Real.exp (-T)) * (totalWeight w) ^ 2 * energy p f ≤
        energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ∧
      energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ≤
        (totalWeight w) ^ 2 * energy p f := by
  sorry

omit finiteK finiteΩ in theorem mixture_mass_nonneg (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    ∀ z, 0 ≤ mixtureMass r p q z := by
  sorry

theorem mixture_mass_one (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hp : ∑ k, p k = 1) (hq : ∑ ω, q ω = 1) :
    (∑ z, mixtureMass r p q z) = 1 := by
  sorry

omit finiteI in theorem mixture_coordinate_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : energy p f = v) (hx : ∀ i, energy q (x i) = v) (i : I) :
    energy (mixtureMass r p q) (mixtureScore f x i) = v := by
  sorry

omit finiteI in theorem mixture_coordinate_mean (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ)
    (hp : mean p f = 0) (hx : ∀ i, mean q (x i) = 0) (i : I) :
    mean (mixtureMass r p q) (mixtureScore f x i) = 0 := by
  sorry

theorem test_mixture_error (r a b : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(r * a + (1 - r) * b) - a| ≤ 1 - r := by
  sorry

theorem simultaneous_coupling (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : ℕ) :
    1 - (L : ℝ) * ε ≤ (1 - ε) ^ L := by
  sorry

theorem replicated_log_score (w : I → ℝ) (counts : K → ℝ) (logp : K → ℝ) :
    (∑ i, w i * ∑ k, counts k * logp k) =
      totalWeight w * ∑ k, counts k * logp k := by
  sorry

theorem replicated_contrast (W l₀ l₁ : ℝ) :
    2 * (W * l₁ - W * l₀) = W * (2 * (l₁ - l₀)) := by
  sorry

theorem effective_replication_bound (V W v r : ℝ) (hV : 0 < V)
    (hr : 0 < r) (hbound : r * W ^ 2 * v ≤ V) :
    W ^ 2 * v / V ≤ 1 / r := by
  sorry

end QuartetReplicationChallenge
