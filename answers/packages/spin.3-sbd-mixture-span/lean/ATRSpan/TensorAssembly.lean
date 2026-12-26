import ATRSpan.ExplicitBasis
import SBDSpan.FiniteTensor

/-! Finite tensor assembly for the reversible span.  These are elementary
linear-algebra lemmas; the tree module must supply the genuine model witnesses.
The final model theorem must instantiate, rather than assume, those witnesses. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J]

abbrev Tensor (ι κ : Type*) := (ι → κ) → ℝ

def pairMarginal (p : Tensor ι κ) (i j : ι) (a b : κ) : ℝ :=
  ∑ x, if x i = a ∧ x j = b then p x else 0

def PairSymmetric (p : Tensor ι κ) : Prop :=
  ∀ i j a b, pairMarginal p i j a b = pairMarginal p i j b a

def LinearConstraints (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  SBDSpan.CommonMarginals π p ∧ PairSymmetric p

def coordinateEval (r : κ) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def interactionML (π : κ → ℝ) (S : Finset ι) :
    ((i : S) → (κ → ℝ)) →ₘₗ[ℝ] Tensor ι κ :=
  MultilinearMap.pi fun y =>
    (∏ i ∈ Sᶜ, π (y i)) •
      ((MultilinearMap.mkPiAlgebra ℝ S ℝ).compLinearMap
        (fun i => coordinateEval (y i)))

theorem interactionML_apply (π : κ → ℝ) (S : Finset ι)
    (v : (i : S) → κ → ℝ) (y : ι → κ) :
    interactionML π S v y = (∏ i : S, v i (y i)) * ∏ i ∈ Sᶜ, π (y i) := by
  simp [interactionML, coordinateEval, MultilinearMap.pi_apply,
    MultilinearMap.compLinearMap_apply, mul_comm]

theorem interactionML_centeredMonomial (π : κ → ℝ) (S : Finset ι)
    (v : ι → κ → ℝ) :
    interactionML π S (fun i => v i) = SBDSpan.centeredMonomial π v S := by
  funext y
  rw [interactionML_apply, SBDSpan.centeredMonomial_split]
  rw [Finset.prod_coe_sort (s := S) (f := fun i => v i (y i))]

def basisInteraction (π : κ → ℝ) (f : J → κ → ℝ)
    (S : Finset ι) (mode : S → J) : Tensor ι κ :=
  interactionML π S (fun i b => π b * f (mode i) b)

theorem centered_coordinate_basis (π : κ → ℝ) (f : J → κ → ℝ)
    (hc : ∀ x y, π y * (1 + ∑ j, f j x * f j y) = if x = y then 1 else 0)
    (x y : κ) :
    (if x = y then (1 : ℝ) else 0) - π y = ∑ j, f j x * (π y * f j y) := by
  calc
    _ = π y * ∑ j, f j x * f j y := by linarith [hc x y]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem coordinate_monomial_mem_of_basis (π : κ → ℝ) (f : J → κ → ℝ)
    (hc : ∀ x y, π y * (1 + ∑ j, f j x * f j y) = if x = y then 1 else 0)
    (P : Submodule ℝ (Tensor ι κ)) (S : Finset ι)
    (hgen : ∀ mode : S → J, basisInteraction π f S mode ∈ P) (x : ι → κ) :
    SBDSpan.centeredMonomial π (fun i b => (if x i = b then 1 else 0) - π b) S ∈ P := by
  rw [← interactionML_centeredMonomial]
  have hvec : (fun i : S => fun b => (if x i = b then (1 : ℝ) else 0) - π b) =
      (fun i : S => ∑ j : J, f j (x i) • (fun b => π b * f j b)) := by
    funext i b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact centered_coordinate_basis π f hc (x i) b
  rw [hvec, MultilinearMap.map_sum]
  apply Submodule.sum_mem
  intro mode _
  rw [MultilinearMap.map_smul_univ]
  exact P.smul_mem _ (hgen mode)

theorem centeredInteraction_mem_of_basis (π : κ → ℝ) (f : J → κ → ℝ)
    (hc : ∀ x y, π y * (1 + ∑ j, f j x * f j y) = if x = y then 1 else 0)
    (P : Submodule ℝ (Tensor ι κ)) (S : Finset ι)
    (hgen : ∀ mode : S → J, basisInteraction π f S mode ∈ P) (p : Tensor ι κ) :
    SBDSpan.centeredInteraction π p S ∈ P := by
  have he : SBDSpan.centeredInteraction π p S =
      ∑ x : ι → κ, p x • SBDSpan.centeredMonomial π
        (fun i b => (if x i = b then 1 else 0) - π b) S := by
    funext y
    simp [SBDSpan.centeredInteraction]
  rw [he]
  apply Submodule.sum_mem
  intro x _
  exact P.smul_mem _ (coordinate_monomial_mem_of_basis π f hc P S hgen x)

def pairInteraction (π : κ → ℝ) (i j : ι) (u v : κ → ℝ) : Tensor ι κ :=
  interactionML π {i, j} (fun k => if (k : ι) = i then u else v)

theorem pairInteraction_apply (π : κ → ℝ) (i j : ι) (hij : i ≠ j)
    (u v : κ → ℝ) (y : ι → κ) :
    pairInteraction π i j u v y =
      (u (y i) * v (y j)) * ∏ k ∈ ({i, j} : Finset ι)ᶜ, π (y k) := by
  rw [pairInteraction, interactionML_apply]
  rw [Finset.prod_coe_sort (s := {i,j}) (f := fun k => (if k = i then u else v) (y k))]
  simp [hij, Ne.symm hij]

theorem pair_polarization (π : κ → ℝ) (i j : ι) (hij : i ≠ j) (u v : κ → ℝ) :
    pairInteraction π i j u v + pairInteraction π i j v u =
      pairInteraction π i j (u + v) (u + v) -
        pairInteraction π i j u u - pairInteraction π i j v v := by
  funext y
  simp only [Pi.add_apply, Pi.sub_apply, pairInteraction_apply π i j hij]
  ring

theorem pair_cross_mem (π : κ → ℝ) (i j : ι) (hij : i ≠ j)
    (P : Submodule ℝ (Tensor ι κ))
    (hsquares : ∀ u : κ → ℝ, (∑ a, u a) = 0 → pairInteraction π i j u u ∈ P)
    (u v : κ → ℝ) (hu : ∑ a, u a = 0) (hv : ∑ a, v a = 0) :
    pairInteraction π i j u v + pairInteraction π i j v u ∈ P := by
  rw [pair_polarization π i j hij]
  apply P.sub_mem
  · apply P.sub_mem
    · apply hsquares
      simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hv, add_zero]
    · exact hsquares u hu
  · exact hsquares v hv

theorem pairMarginal_weighted_sum (p : Tensor ι κ) (i j : ι) (F : κ → κ → ℝ) :
    (∑ a, ∑ b, pairMarginal p i j a b * F a b) =
      ∑ x, p x * F (x i) (x j) := by
  simp only [pairMarginal, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ x : ι → κ, ∑ b,
        (if x i = a ∧ x j = b then p x else 0) * F a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ x : ι → κ, ∑ a, ∑ b,
        (if x i = a ∧ x j = b then p x else 0) * F a b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp [ite_and, ite_mul]

theorem centeredInteraction_pair (π : κ → ℝ) (p : Tensor ι κ)
    (i j : ι) (hij : i ≠ j) :
    SBDSpan.centeredInteraction π p {i, j} =
      ∑ a : κ, ∑ b : κ, pairMarginal p i j a b •
        pairInteraction π i j (fun t => (if a = t then 1 else 0) - π t)
          (fun t => (if b = t then 1 else 0) - π t) := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [pairMarginal_weighted_sum]
  unfold SBDSpan.centeredInteraction
  apply Finset.sum_congr rfl
  intro x _
  rw [SBDSpan.centeredMonomial_split, pairInteraction_apply π i j hij]
  simp [hij]

theorem centeredInteraction_pair_mem (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (P : Submodule ℝ (Tensor ι κ)) (p : Tensor ι κ) (hp : PairSymmetric p)
    (i j : ι) (hij : i ≠ j)
    (hsquares : ∀ u : κ → ℝ, (∑ a, u a) = 0 → pairInteraction π i j u u ∈ P) :
    SBDSpan.centeredInteraction π p {i, j} ∈ P := by
  let c : κ → κ → ℝ := fun a t => (if a = t then 1 else 0) - π t
  have hc (a : κ) : ∑ t, c a t = 0 := by simp [c, Finset.sum_sub_distrib, hs]
  let A : Tensor ι κ := ∑ a : κ, ∑ b : κ,
    pairMarginal p i j a b • pairInteraction π i j (c a) (c b)
  let B : Tensor ι κ := ∑ a : κ, ∑ b : κ,
    pairMarginal p i j a b • pairInteraction π i j (c b) (c a)
  have heA : SBDSpan.centeredInteraction π p {i,j} = A := centeredInteraction_pair π p i j hij
  have heB : B = A := by
    dsimp [A, B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hp i j b a]
  have hsum : A + B = ∑ a : κ, ∑ b : κ, pairMarginal p i j a b •
      (pairInteraction π i j (c a) (c b) + pairInteraction π i j (c b) (c a)) := by
    simp only [A, B, smul_add, Finset.sum_add_distrib]
  have hmem : A + B ∈ P := by
    rw [hsum]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    apply P.smul_mem
    exact pair_cross_mem π i j hij P hsquares (c a) (c b) (hc a) (hc b)
  have hscale : (1 / 2 : ℝ) • (A + B) = A := by
    rw [heB]
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [heA, ← hscale]
  exact P.smul_mem _ hmem

/-- The complete finite tensor reduction.  Genuine model witnesses for the
three displayed families suffice; no probabilistic or graph claim is assumed. -/
theorem tensor_mem_of_generators (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (f : J → κ → ℝ)
    (hc : ∀ x y, π y * (1 + ∑ j, f j x * f j y) = if x = y then 1 else 0)
    (P : Submodule ℝ (Tensor ι κ))
    (hbase : SBDSpan.base (ι := ι) π ∈ P)
    (hhigh : ∀ S : Finset ι, 3 ≤ S.card → ∀ mode : S → J,
      basisInteraction π f S mode ∈ P)
    (hpair : ∀ i j : ι, i ≠ j → ∀ u : κ → ℝ,
      (∑ a, u a) = 0 → pairInteraction π i j u u ∈ P)
    (p : Tensor ι κ) (hp : LinearConstraints π p) : p ∈ P := by
  rw [SBDSpan.commonMarginals_decomposition π p hp.1]
  apply P.add_mem
  · exact P.smul_mem _ hbase
  · apply Submodule.sum_mem
    intro S hS
    have htwo : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    by_cases hlarge : 3 ≤ S.card
    · exact centeredInteraction_mem_of_basis π f hc P S (hhigh S hlarge) p
    · have heq : S.card = 2 := by omega
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp heq
      exact centeredInteraction_pair_mem π hs P p hp.2 i j hij (hpair i j hij)

end ATRSpan
