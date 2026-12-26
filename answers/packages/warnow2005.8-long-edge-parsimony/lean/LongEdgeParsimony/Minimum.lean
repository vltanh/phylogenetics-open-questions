module

public import LongEdgeParsimony.Endpoint

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}

theorem minimum_le {S : Type*} (T : LongEdgeParsimony.BinaryTree V)
    (cost : (V → S) → ℕ) (D A : V → S) (h : Fits T D A) : Minimum cost T D ≤ cost A :=
  Nat.sInf_le (s := {x | ∃ X, Fits T D X ∧ x = cost X}) ⟨A,h,rfl⟩

theorem minimum_attained {S : Type*} (T : LongEdgeParsimony.BinaryTree V)
    (cost : (V → S) → ℕ) (D : V → S) : ∃ A, Fits T D A ∧ Minimum cost T D = cost A :=
  Nat.sInf_mem (s := {x | ∃ X, Fits T D X ∧ x = cost X})
    ⟨cost D, D, fun _ _ => rfl, rfl⟩

theorem best_bits (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) :
    ∃ X : V → Bits b, Fits T D X ∧
      (∑ e ∈ Edges T, (changes (X (ends e).1) (X (ends e).2)).card) = BinaryMinimum T D := by
  choose Y hY hp using (fun i : Fin b => minimum_attained T (BitsCost T) (fun v => D v i))
  refine ⟨fun v i => Y i v, fun v hv => funext (fun i => hY i v hv), ?_⟩
  rw [bit_sum T (fun v i => Y i v), BinaryMinimum]
  exact sum_congr rfl fun i _ => (hp i).symm

def allFeatures (L : Layout M b) : Finset (Adjacency M) :=
  univ.image (fun p : Fin b × Bool × Bool => Feature L p.1 p.2.1 p.2.2)

noncomputable def featureCost (T : LongEdgeParsimony.BinaryTree V) (L : Layout M b)
    (A : V → Genome M) : ℕ := ∑ f ∈ allFeatures L, (Boundary T (Support A f)).card

def coreFit (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (L : Layout M b) (A : V → Genome M) : Prop :=
  ∀ v ∈ Leaves T, ∃ t, (A v).val = CoreWord L (D v) ++ t

def readBit (U : Finset V) (c : Bool) (v : V) : Bool :=
  if v ∈ U then c else !c

theorem feature_read (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (L : Layout M b) (A : V → Genome M) (h : coreFit T D L A)
    (i : Fin b) (a c : Bool) :
    Fits T (fun v => D v i) (readBit (Support A (Feature L i a c)) c) := by
  intro v hv
  have hh := feature_at L (D v) (A v) (h v hv) i a c
  simp only [readBit, Support, mem_filter, mem_univ, true_and, hh]
  cases D v i <;> cases c <;> simp

theorem read_boundary (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) (c : Bool) :
    Boundary T (univ.filter (fun v => readBit U c v = true)) = Boundary T U := by
  cases c
  · have he : univ.filter (fun v => readBit U false v = true) = Uᶜ := by
      ext v
      by_cases h : v ∈ U <;> simp [readBit,h]
    rw [he, boundary_complement]
  · congr 1
    ext v
    by_cases h : v ∈ U <;> simp [readBit,h]

theorem feature_floor (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (L : Layout M b) (A : V → Genome M) (h : coreFit T D L A) :
    4 * BinaryMinimum T D ≤ featureCost T L A ∧
    (featureCost T L A ≤ 4 * BinaryMinimum T D →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i)) := by
  let f := fun p : Fin b × Bool × Bool => Minimum (BitsCost T) T (fun v => D v p.1)
  let g := fun p : Fin b × Bool × Bool =>
    (Boundary T (Support A (Feature L p.1 p.2.1 p.2.2))).card
  have hf : (∑ p, f p) = 4 * BinaryMinimum T D := by
    rw [Fintype.sum_prod_type]
    simp [f, BinaryMinimum, ← mul_sum]
  have hg : (∑ p, g p) = featureCost T L A := by
    rw [featureCost, allFeatures, sum_image (feature_injective L).injOn]
  have hle (p) (_ : p ∈ univ) : f p ≤ g p := by
    obtain ⟨i, a, c⟩ := (p : Fin b × Bool × Bool)
    have hp := minimum_le T (BitsCost T) _ _ (feature_read T D L A h i a c)
    rw [BitsCost, read_boundary] at hp
    exact hp
  rw [← hf, ← hg]
  refine ⟨sum_le_sum hle, fun he i a c => ?_⟩
  exact ((sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) he)
    (i,a,c) (mem_univ _)).symm

theorem feature_bound (T : LongEdgeParsimony.BinaryTree V) (L : Layout M b)
    (A : V → Genome M) : featureCost T L A ≤ 2 * BCost T A := by
  rw [← breakpoint_sum]
  exact sum_le_sum_of_subset (subset_univ _)

end LongEdgeParsimonyProof
