module

public import Mathlib

/-! The binary homogeneous model uses four common transition parameters and
sums over states at hidden vertices under Eriksson's uniform-root convention.
Vertices are topologically numbered. The targets state pruning correctness,
the degree-wise coefficient test, the compressed graph characterization,
and the full ideals in two small examples. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace HiddenInvariants

abbrev Parameter := Fin 2 × Fin 2
abbrev ParamPoly := MvPolynomial Parameter ℂ
abbrev Vertex (e : ℕ) := Fin (e + 1)
abbrev Parent (e : ℕ) := Fin e → Vertex e
abbrev Assignment (e : ℕ) := Vertex e → Fin 2
abbrev ObservedPattern {e : ℕ} (O : Finset (Vertex e)) := (v : O) → Fin 2

def Ordered {e : ℕ} (parent : Parent e) : Prop :=
  ∀ edge, (parent edge).val < edge.succ.val

noncomputable def labelMask {e : ℕ} {O : Finset (Vertex e)} (τ : ObservedPattern O)
    (v : Vertex e) (i : Fin 2) : ParamPoly :=
  if h : v ∈ O then (if τ ⟨v, h⟩ = i then 1 else 0) else 1

noncomputable def direct {e : ℕ} (parent : Parent e) {O : Finset (Vertex e)}
    (τ : ObservedPattern O) : ParamPoly :=
  ∑ σ : Assignment e,
    (∏ v : Vertex e, labelMask τ v (σ v)) *
      ∏ edge : Fin e, MvPolynomial.X (σ (parent edge), σ edge.succ)

abbrev Table (e : ℕ) := Vertex e → Fin 2 → ParamPoly

noncomputable def update {e : ℕ} (parent : Parent e) {O : Finset (Vertex e)}
    (τ : ObservedPattern O) (table : Table e) (u : Vertex e) : Table e :=
  Function.update table u (fun i =>
    labelMask τ u i *
      ∏ edge ∈ Finset.univ.filter (fun edge : Fin e => parent edge = u),
        ∑ j : Fin 2, MvPolynomial.X (i, j) * table edge.succ j)

noncomputable def prune {e : ℕ} (parent : Parent e) {O : Finset (Vertex e)}
    (τ : ObservedPattern O) : ParamPoly :=
  let table := ((List.finRange (e + 1)).reverse).foldl (update parent τ) (fun _ _ => 0)
  table 0 0 + table 0 1

def monDegree {α : Type*} (m : α →₀ ℕ) : ℕ := m.sum (fun _ n => n)

def Degree {α : Type*} (b : ℕ) (p : MvPolynomial α ℂ) : Prop :=
  ∀ m ∈ p.support, monDegree m = b

noncomputable def image {α : Type*} (P : α → ParamPoly) :
    MvPolynomial α ℂ →+* ParamPoly :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ) P

noncomputable def imageMonomial {α : Type*} (P : α → ParamPoly) (m : α →₀ ℕ) : ParamPoly :=
  m.prod (fun i n => P i ^ n)

noncomputable def matrixProduct {α : Type*} (P : α → ParamPoly) (f : MvPolynomial α ℂ)
    (row : Parameter →₀ ℕ) : ℂ :=
  ∑ m ∈ f.support, MvPolynomial.coeff m f * MvPolynomial.coeff row (imageMonomial P m)

noncomputable def degreePart {α : Type*} (b : ℕ) (f : MvPolynomial α ℂ) : MvPolynomial α ℂ :=
  ∑ m ∈ f.support, if monDegree m = b then MvPolynomial.monomial m (MvPolynomial.coeff m f) else 0

noncomputable def graphIdeal {α : Type*} (P : α → ParamPoly) :
    Ideal (MvPolynomial (Parameter ⊕ α) ℂ) :=
  Ideal.span (Set.range (fun i : α =>
    MvPolynomial.X (Sum.inr i) - MvPolynomial.rename Sum.inl (P i)))

noncomputable def linearExpansion {α : Type*} (keep : Finset α) (c : α → keep → ℂ)
    (i : α) : MvPolynomial keep ℂ :=
  ∑ j : keep, MvPolynomial.C (c i j) * MvPolynomial.X j

noncomputable def lift {α : Type*} {keep : Finset α} (f : MvPolynomial keep ℂ) :
    MvPolynomial α ℂ := MvPolynomial.rename Subtype.val f

noncomputable def compressedIdeal {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ) : Ideal (MvPolynomial α ℂ) :=
  let graph := graphIdeal (fun j : keep => P j)
  Ideal.span (Set.range (fun i : α => MvPolynomial.X i - lift (linearExpansion keep c i)) ∪
    {g | ∃ f : MvPolynomial keep ℂ,
      MvPolynomial.rename Sum.inr f ∈ graph ∧ g = lift f})

noncomputable def cherryCoordinates (i : Fin 4) : ParamPoly :=
  let a : ParamPoly := MvPolynomial.X (0, 0)
  let b : ParamPoly := MvPolynomial.X (0, 1)
  let c : ParamPoly := MvPolynomial.X (1, 0)
  let d : ParamPoly := MvPolynomial.X (1, 1)
  (![a ^ 2 + c ^ 2, a * b + c * d, a * b + c * d, b ^ 2 + d ^ 2] : Fin 4 → ParamPoly) i

noncomputable def starCoordinates (j : Fin 5) : ParamPoly :=
  MvPolynomial.X (0, 0) ^ (4 - j.val) * MvPolynomial.X (0, 1) ^ j.val +
    MvPolynomial.X (1, 0) ^ (4 - j.val) * MvPolynomial.X (1, 1) ^ j.val

noncomputable def hankelCubic : MvPolynomial (Fin 5) ℂ :=
  let z := fun j : Fin 5 => (MvPolynomial.X j : MvPolynomial (Fin 5) ℂ)
  z 0 * z 2 * z 4 + 2 * z 1 * z 2 * z 3 -
    z 0 * z 3 ^ 2 - z 4 * z 1 ^ 2 - z 2 ^ 3

end HiddenInvariants
-- END SHARED DEFINITIONS

namespace HiddenInvariantsChallenge

open HiddenInvariants

theorem pruning {e : ℕ} (parent : Parent e) (h : Ordered parent)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) :
    prune parent τ = direct parent τ ∧
      Degree e (direct parent τ) ∧ direct parent τ ≠ 0 ∧
      (direct parent τ).support.card ≤ Nat.choose (e + 3) 3 := by
  sorry

theorem coefficient_kernel {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    image P f = 0 ↔
      ∀ row : Parameter →₀ ℕ, monDegree row = e * b → matrixProduct P f row = 0 := by
  sorry

theorem by_homogeneous_parts {α : Type*} (P : α → ParamPoly) {e : ℕ}
    (he : 0 < e) (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) :
    image P f = 0 ↔ ∀ b : ℕ, image P (degreePart b f) = 0 := by
  sorry

theorem compressed_graph {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ)
    (expand : ∀ i, image (fun j : keep => P j) (linearExpansion keep c i) = P i)
    (identity : ∀ j : keep, linearExpansion keep c j = MvPolynomial.X j) :
    RingHom.ker (image P) = compressedIdeal P keep c := by
  sorry

theorem examples :
    RingHom.ker (image cherryCoordinates) =
      Ideal.span {MvPolynomial.X (2 : Fin 4) - MvPolynomial.X (1 : Fin 4)} ∧
    RingHom.ker (image starCoordinates) = Ideal.span {hankelCubic} := by
  sorry

end HiddenInvariantsChallenge
