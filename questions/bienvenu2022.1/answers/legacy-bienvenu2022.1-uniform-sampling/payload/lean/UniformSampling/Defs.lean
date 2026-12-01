import Mathlib

/-! Definitions for the exact finite construction records of Chang et al.'s
recurrence. These records are not silently identified with literal words or
phylogenetic DAGs. Those interpretations are the published/prose bridge stated
in PROOF_SCOPE.md. No such bridge is an axiom of this Lean project. -/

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
