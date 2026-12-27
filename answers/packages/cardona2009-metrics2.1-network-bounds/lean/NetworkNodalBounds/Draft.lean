module

public import Mathlib

public section

namespace NetworkNodalBoundsChallenge

structure Network (n : ℕ) where
  Vertex : Type
  verticesFinite : Fintype Vertex
  arc : Vertex → Vertex → Bool
  root : Vertex
  label : Fin n → Vertex

def Network.IsPath {n : ℕ} (N : Network n)
    (u v : N.Vertex) (p : List N.Vertex) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧
    ∀ e ∈ p.zip (p.drop 1), N.arc e.1 e.2 = true

def Network.Reaches {n : ℕ} (N : Network n) (u v : N.Vertex) : Prop :=
  ∃ p, N.IsPath u v p

def Network.inDegree {n : ℕ} (N : Network n) (v : N.Vertex) : ℕ :=
  ((@Finset.univ N.Vertex N.verticesFinite).filter (fun w => N.arc w v = true)).card

def Network.outDegree {n : ℕ} (N : Network n) (v : N.Vertex) : ℕ :=
  ((@Finset.univ N.Vertex N.verticesFinite).filter (fun w => N.arc v w = true)).card

def Network.IsTreeVertex {n : ℕ} (N : Network n) (v : N.Vertex) : Prop :=
  N.inDegree v ≤ 1

/-- The full nonbinary class in Section 2 of Cardona et al. -/
def Network.IsTCTC {n : ℕ} (N : Network n) : Prop :=
  N.inDegree N.root = 0 ∧
    (∀ v, N.Reaches N.root v) ∧
    (∀ v p, N.IsPath v v p → p.length = 1) ∧
    Function.Injective N.label ∧
    (∀ v, N.outDegree v = 0 ↔ ∃ i, N.label i = v) ∧
    (∀ v, N.IsTreeVertex v → N.outDegree v ≠ 1) ∧
    (∀ v, ¬ N.IsTreeVertex v →
      N.outDegree v = 1 ∧ ∀ w, N.arc v w = true → N.IsTreeVertex w) ∧
    (∀ v, 0 < N.outDegree v → ∃ w, N.arc v w = true ∧ N.IsTreeVertex w) ∧
    ∃ time : N.Vertex → ℕ, ∀ u v, N.arc u v = true →
      (N.IsTreeVertex v → time u < time v) ∧ (¬ N.IsTreeVertex v → time u = time v)

def Network.IsBinary {n : ℕ} (N : Network n) : Prop :=
  ∀ v, N.inDegree v ≤ 2 ∧ N.outDegree v ≤ 2

def Network.IsStrictAncestor {n : ℕ} (N : Network n) (u v : N.Vertex) : Prop :=
  N.Reaches u v ∧ ∀ p, N.IsPath N.root v p → u ∈ p

def Network.IsCommonSemistrict {n : ℕ} (N : Network n)
    (i j : Fin n) (v : N.Vertex) : Prop :=
  N.Reaches v (N.label i) ∧ N.Reaches v (N.label j) ∧
    (N.IsStrictAncestor v (N.label i) ∨ N.IsStrictAncestor v (N.label j))

def Network.IsLCSA {n : ℕ} (N : Network n) (i j : Fin n) (v : N.Vertex) : Prop :=
  N.IsCommonSemistrict i j v ∧ ∀ w, N.IsCommonSemistrict i j w → N.Reaches w v

noncomputable def Network.split {n : ℕ} (N : Network n) (i j : Fin n) : ℕ :=
  sInf {d : ℕ | ∃ v p, N.IsLCSA i j v ∧ N.IsPath v (N.label i) p ∧ d = p.length - 1}

noncomputable def Network.depth {n : ℕ} (N : Network n) (i : Fin n) : ℕ :=
  sSup {d : ℕ | ∃ p, N.IsPath N.root (N.label i) p ∧ d = p.length - 1}

noncomputable def nodal {n : ℕ} (N M : Network n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 ≠ ij.2)).sum fun ij =>
    let a := N.split ij.1 ij.2
    let b := M.split ij.1 ij.2
    (a - b) + (b - a)

def upperValue (n : ℕ) : ℕ := (n - 1) * (n * (2 * n - 4) - (n - 1) ^ 2 / 4)

def familyValue (n : ℕ) : ℕ :=
  let m := n - 1
  2 * (m ^ 3 - m) / 3 - 2 * (m - 1) + m ^ 2 / 2

def depthCapacity (n birthIndex : ℕ) : ℕ :=
  if birthIndex < 2 then n - 1 else n + birthIndex - 2

/-- Lemma 1. Reverse the published sequence of one-leaf reductions. -/
theorem depth_envelope {n : ℕ} (hn : 2 ≤ n) (N : Network n) (hN : N.IsTCTC) :
    ∃ birthOrder : Fin n ≃ Fin n,
      ∀ j, N.depth (birthOrder j) ≤ depthCapacity n j.val := by
  -- Corollary 1 of the source decomposes the network into the T, R and H expansions.
  -- The old leaves gain at most one arc and the new leaf at most two.
  sorry

/-- The upper half of Theorem 1. -/
theorem network_upper_bound {n : ℕ} (hn : 3 ≤ n) (N M : Network n)
    (hN : N.IsTCTC) (hM : M.IsTCTC) :
    nodal N M ≤ upperValue n := by
  -- Bound each row by the maximum depth minus one. Apply depth_envelope
  -- in the two networks and sum the n largest values in the joint capacity list.
  sorry

/-- Root, leaf, or one of (a,b,h) at a stage. Stages are indexed from zero. -/
abbrev FamilyVertex (n : ℕ) := Unit ⊕ (Fin n ⊕ (Fin (n - 2) × Fin 3))

def familyArc {n : ℕ} : FamilyVertex n → FamilyVertex n → Bool
  | .inl (), .inr (.inr (stage, kind)) => decide (stage.val = 0 ∧ kind.val ≠ 2)
  | .inr (.inr (stage, kind)), .inr (.inr (next, target)) =>
      decide (
        (next = stage ∧ target.val = 2 ∧ kind.val ≠ 2) ∨
        (next.val = stage.val + 1 ∧ kind.val = 0 ∧ target.val = 0) ∨
        (next.val = stage.val + 1 ∧ kind.val = 2 ∧ target.val = 1))
  | .inr (.inr (stage, kind)), .inr (.inl leaf) =>
      decide (
        (kind.val = 0 ∧ stage.val + 1 = n - 2 ∧ leaf.val = 0) ∨
        (kind.val = 1 ∧ leaf.val = stage.val + 1) ∨
        (kind.val = 2 ∧ stage.val + 1 = n - 2 ∧ leaf.val = n - 1))
  | _, _ => false

/-- A permutation assigns labels to positions. Position zero is the fixed leaf. -/
def familyNetwork {n : ℕ} (position : Fin n ≃ Fin n) : Network n where
  Vertex := FamilyVertex n
  verticesFinite := inferInstance
  arc := familyArc
  root := .inl ()
  label := fun i => .inr (.inl (position i))

def FixesFirst {n : ℕ} (p : Fin n ≃ Fin n) : Prop :=
  ∀ i, i.val = 0 → (p i).val = 0

def ReverseOthers {n : ℕ} (p q : Fin n ≃ Fin n) : Prop :=
  FixesFirst p ∧ FixesFirst q ∧ ∀ i, 0 < i.val → (p i).val + (q i).val = n

def familySplit (n i j : ℕ) : ℕ :=
  if i = j then 0
  else if i = 0 then n - j
  else if j = 0 then if i = 1 ∨ i = n - 1 then 2 else 3
  else if i < j then 1
  else 2 * (i - j) + (if i = n - 1 then 0 else 1)

/-- The binary construction and the temporal representation in Section 3. -/
theorem family_network_valid {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n) :
    (familyNetwork p).IsTCTC ∧ (familyNetwork p).IsBinary := by
  -- Time is stage + 1 on the three stage vertices, and parent time + 1 on leaves.
  sorry

/-- The two entry formulas in Section 3, using zero-based positions. -/
theorem family_split_formula {n : ℕ} (hn : 3 ≤ n) (p : Fin n ≃ Fin n)
    (i j : Fin n) (hij : i ≠ j) :
    (familyNetwork p).split i j = familySplit n (p i).val (p j).val := by
  -- Identify strict ancestors using the two paths to each hybrid.
  -- Count arcs from the resulting semistrict ancestor.
  sorry

/-- The exact diameter of the fixed-leaf family, Theorem 2. -/
theorem fixed_leaf_family_diameter (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {d : ℕ | ∃ p q : Fin n ≃ Fin n,
      FixesFirst p ∧ FixesFirst q ∧ nodal (familyNetwork p) (familyNetwork q) = d}
      (familyValue n) ∧
    ∃ p q : Fin n ≃ Fin n, ReverseOthers p q ∧
      nodal (familyNetwork p) (familyNetwork q) = familyValue n := by
  -- Use the core overlap, the threshold count in the fixed leaf's row,
  -- and the endpoint-displacement count in that leaf's column.
  sorry

/-- A binary pair witnessing the lower half of Theorem 1. -/
theorem binary_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ N M : Network n, N.IsTCTC ∧ M.IsTCTC ∧ N.IsBinary ∧ M.IsBinary ∧
      nodal N M = familyValue n := by
  obtain ⟨_, p, q, _, heq⟩ := fixed_leaf_family_diameter n hn
  obtain ⟨hp, hp'⟩ := family_network_valid hn p
  obtain ⟨hq, hq'⟩ := family_network_valid hn q
  exact ⟨familyNetwork p, familyNetwork q, hp, hq, hp', hq', heq⟩

end NetworkNodalBoundsChallenge
