import Mathlib

/-! Independent Palomar challenge. These are construction-record, finite-fibre
and arithmetic targets. The graph/word correspondence and literal adjacency-list
refinement are explicitly outside the formal scope. The sorry placeholders below
are intentional challenge holes; Solution and the library contain none. -/

-- BEGIN SHARED DEFINITIONS
namespace UniformSampling

/-- A positive finite specification: disjoint union and Cartesian product. -/
inductive RankSpec where
  | atom : ℕ → RankSpec
  | sum : RankSpec → RankSpec → RankSpec
  | prod : RankSpec → RankSpec → RankSpec

def specSize : RankSpec → ℕ
  | .atom n => n
  | .sum a b => specSize a + specSize b
  | .prod a b => specSize a * specSize b

/-- Construction records retain each union choice and each product coordinate. -/
def Payload : RankSpec → Type
  | .atom n => Fin n
  | .sum a b => Payload a ⊕ Payload b
  | .prod a b => Payload a × Payload b

/-- Concatenation for sums, quotient/remainder for products. In the product,
the right coordinate varies fastest, as the insertion-subset rank does. -/
def rankEquiv : (s : RankSpec) → Payload s ≃ Fin (specSize s)
  | .atom n => Equiv.refl (Fin n)
  | .sum a b => (Equiv.sumCongr (rankEquiv a) (rankEquiv b)).trans finSumFinEquiv
  | .prod a b => (Equiv.prodCongr (rankEquiv a) (rankEquiv b)).trans finProdFinEquiv

def rank (s : RankSpec) : Payload s → Fin (specSize s) := rankEquiv s

def unrank (s : RankSpec) : Fin (specSize s) → Payload s := (rankEquiv s).symm

instance payloadFintype (s : RankSpec) : Fintype (Payload s) :=
  Fintype.ofEquiv (Fin (specSize s)) (rankEquiv s).symm

/-- Ordered union of classes indexed 1 through m. -/
def prefixSpec (F : ℕ → RankSpec) : ℕ → RankSpec
  | 0 => .atom 0
  | m + 1 => .sum (prefixSpec F m) (F (m + 1))

def prefixCount (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => prefixCount a m + a (m + 1)

/-- The exact number of interleavings of the d-1 early copies of the last letter. -/
def insertionChoices (d q k m : ℕ) : ℕ :=
  (q + m + k * (d - 1) - 2).choose (d - 1)

/-- The concrete recursive record specification of equation (2). Impossible
states are empty. The separate k>0 guard prevents truncated subtraction from
creating a false long-letter branch when k=0. -/
def wordSpec (d : ℕ) : ℕ → ℕ → ℕ → RankSpec
  | 0, _, _ => .atom 0
  | 1, k, m => if m = 1 ∧ k ≤ 1 then .atom 1 else .atom 0
  | q + 2, k, m =>
      if 1 ≤ m ∧ m ≤ q + 2 ∧ k ≤ q + 2 then
        .sum (prefixSpec (wordSpec d (q + 1) k) m)
          (if 0 < k then
            .prod (prefixSpec (wordSpec d (q + 1) (k - 1)) m)
              (.atom (insertionChoices d (q + 2) k m))
          else .atom 0)
      else .atom 0

/-- Independently specified scalar recurrence of Chang et al., Proposition 3.7. -/
def wordCount (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, k, m => if m = 1 ∧ k ≤ 1 then 1 else 0
  | q + 2, k, m =>
      if 1 ≤ m ∧ m ≤ q + 2 ∧ k ≤ q + 2 then
        prefixCount (wordCount d (q + 1) k) m +
          (if 0 < k then
            prefixCount (wordCount d (q + 1) (k - 1)) m *
              insertionChoices d (q + 2) k m
          else 0)
      else 0

def allWordSpec (d q k : ℕ) : RankSpec :=
  if q = 0 then .atom (if k = 0 then 1 else 0)
  else prefixSpec (wordSpec d q k) q

def allWordCount (d q k : ℕ) : ℕ :=
  if q = 0 then (if k = 0 then 1 else 0)
  else prefixCount (wordCount d q k) q

/-- A word-construction record and a permutation rank. Literal permutation
unranking and graph decoding are the executable/prose refinement. -/
def codeSpec (d n k : ℕ) : RankSpec :=
  .prod (allWordSpec d (n - 1) k) (.atom n.factorial)

/-- Fibre transport across an actual equivalence, not a cardinality assumption. -/
def fibreEquiv {A B X : Type*} (e : A ≃ B) (D : B → X) (x : X) :
    {a : A // D (e a) = x} ≃ {b : B // D b = x} where
  toFun a := ⟨e a.val, a.property⟩
  invFun b := ⟨e.symm b.val, by simpa only [e.apply_symm_apply] using b.property⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a.val
  right_inv b := by
    apply Subtype.ext
    exact e.apply_symm_apply b.val

/-- The exact mass of a point under a uniform finite source. Nat.card is used
so definitions do not depend on enumeration choices. Applications below have
Fintype instances and therefore finite sources. -/
noncomputable def pointMass {C X : Type*} (D : C → X) (x : X) : ℚ :=
  (Nat.card {c : C // D c = x} : ℚ) / (Nat.card C : ℚ)

end UniformSampling
-- END SHARED DEFINITIONS

namespace UniformSamplingChallenge

open UniformSampling

theorem rank_unrank (s : RankSpec) (z : Fin (specSize s)) :
    rank s (unrank s z) = z := by
  sorry

theorem unrank_rank (s : RankSpec) (x : Payload s) :
    unrank s (rank s x) = x := by
  sorry

theorem wordSpec_size (d q k m : ℕ) :
    specSize (wordSpec d q k m) = wordCount d q k m := by
  sorry

theorem prefixCount_eq_sum (a : ℕ → ℕ) (m : ℕ) :
    prefixCount a m = ∑ j ∈ Finset.range m, a (j + 1) := by
  sorry

theorem construction_cardinality (d n k : ℕ) :
    Nat.card (Payload (codeSpec d n k)) =
      allWordCount d (n - 1) k * n.factorial := by
  sorry

theorem constant_fibre_uniform {C X : Type*} [Fintype C] [Fintype X]
    (D : C → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : C // D c = x} = f) (x : X) :
    pointMass D x = 1 / (Nat.card X : ℚ) := by
  sorry

theorem unrank_uniform (s : RankSpec) {X : Type*} [Fintype X]
    (D : Payload s → X) (f : ℕ) (hf : 0 < f)
    (h : ∀ x, Nat.card {c : Payload s // D c = x} = f) (x : X) :
    pointMass (fun z : Fin (specSize s) => D (unrank s z)) x =
      1 / (Nat.card X : ℚ) := by
  sorry

theorem mixture_weight_identity (n k c T : ℕ) (hk : k ≤ n - 1)
    (h : n.factorial * c = 2 ^ (n - k - 1) * T) :
    n.factorial * (2 ^ k * c) = 2 ^ (n - 1) * T := by
  sorry

theorem rational_activity_identity (a b : ℚ) (k K : ℕ) (hb : b ≠ 0)
    (hk : k ≤ K) :
    a ^ k * b ^ (K - k) = b ^ K * (a / b) ^ k := by
  sorry

theorem mixture_point_probability {I : Type*} [Fintype I]
    (T a w : I → ℚ) (s : ℚ) (hs : s ≠ 0)
    (h : ∀ i, w i = s * (T i * a i)) (i : I) (hT : T i ≠ 0) :
    (w i / (∑ j : I, w j)) * (1 / T i) =
      a i / (∑ j : I, T j * a j) := by
  sorry

end UniformSamplingChallenge
