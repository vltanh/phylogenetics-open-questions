import YoungMixtures.ThreeLeaves
import YoungMixtures.JohnsonInverse
import YoungMixtures.JohnsonOrbits

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

section StarModels
variable {K : Type} [Field K]

def starTree : Tree := .node (Fin 3) inferInstance (fun _ => .leaf)

def starLabels : starTree.Leaves ≃ Fin 3 where
  toFun l := l.1
  invFun i := ⟨i,()⟩
  left_inv := by rintro ⟨i,u⟩; cases u; rfl
  right_inv := by intro i; rfl

theorem starColumn_generator (q : ℕ) (t : Fin 27) :
    AlgebraicGenerator group (starColumn (K := K) q t) := by
  refine ⟨starTree,starLabels,fun _ => 1,
    fun i => (orbital (columns t i),()),⟨inferInstance,fun _ => trivial⟩,
    (by intro g hg b; rfl),?_,?_⟩
  · intro i
    exact ⟨orbital_invariant _,trivial⟩
  · funext x
    simp [Tree.distribution,Tree.conditional,starTree,starLabels,starColumn,mul_ite,Function.comp_def]
    rfl

theorem starColumn_mem (q : ℕ) (t : Fin 27) :
    starColumn (K := K) q t ∈ mixtureSpan group :=
  Submodule.subset_span (starColumn_generator q t)

theorem orbital_expansion (q : ℕ) (v : Fin 3 → K) (a b : JState q) :
    v (overlap a b) = ∑ r, v r * orbital r a b := by
  simp [orbital,mul_ite]

/-- Multilinearity is expanded only after the literal tree has been reduced to a star. -/
theorem star_expansion (q : ℕ) (c : K) (v : Fin 3 → Fin 3 → K)
    (x : Fin 3 → JState q) :
    (∑ h, c * ∏ i, v i (overlap h (x i))) =
      ∑ t, (c * ∏ i, v i (columns t i)) * starColumn q t x := by
  calc
    _ = ∑ h, c * ∏ i, ∑ r, v i r * orbital r h (x i) := by
      simp_rw [← orbital_expansion]
    _ = ∑ h, c * ∑ a : Fin 3 → Fin 3,
        ∏ i, v i (a i) * orbital (a i) h (x i) := by
      simp_rw [Fintype.prod_sum]
    _ = ∑ a : Fin 3 → Fin 3, ∑ h,
        c * ((∏ i, v i (a i)) * ∏ i, orbital (a i) h (x i)) := by
      simp_rw [Finset.mul_sum,Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
    _ = ∑ a : Fin 3 → Fin 3,
        (c * ∏ i, v i (a i)) * ∑ h, ∏ i, orbital (a i) h (x i) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring
    _ = _ := by
      simpa only [columnEquiv,Equiv.coe_ofBijective,starColumn] using
        (columnEquiv.sum_comp (fun a : Fin 3 → Fin 3 =>
          (c * ∏ i, v i (a i)) * ∑ h, ∏ i, orbital (a i) h (x i))).symm

/-- All proper three-leaf topologies and all equivariant parameters are covered. -/
theorem algebraicGenerator_expansion (q : ℕ) (f : Tensor (JState q) (Fin 3) K)
    (hf : AlgebraicGenerator group f) :
    ∃ a : Fin 27 → K, f = ∑ t, a t • starColumn q t := by
  rcases hf with ⟨T,e,π,θ,hT,hπ,hθ,rfl⟩
  let b₀ : JState q := edge q 0 1 (by decide)
  have hπc : π = fun _ => π b₀ := funext (invariant_root_constant π hπ b₀)
  have hcard : Fintype.card T.Leaves = 3 := by
    simpa using Fintype.card_congr e
  obtain ⟨A,hA,hstar⟩ := T.three_leaf_star group hT hcard θ hθ (π b₀)
  choose v hv using fun i : Fin 3 => matrix_as_overlap q (A (e.symm i)) (hA _)
  refine ⟨fun t => π b₀ * ∏ i, v i (columns t i),?_⟩
  funext x
  have hp (s : JState q) :
      (∏ l, A l s (x (e l))) = ∏ i, v i (overlap s (x i)) := by
    calc
      _ = ∏ i, A (e.symm i) s (x i) :=
        Fintype.prod_equiv e _ _ (by intro l; simp)
      _ = _ := by simp_rw [hv]
  calc
    T.distribution e π θ x = ∑ s, π b₀ * ∏ l, A l s (x (e l)) := by
      rw [hπc]
      exact hstar (x ∘ e)
    _ = ∑ s, π b₀ * ∏ i, v i (overlap s (x i)) := by simp_rw [hp]
    _ = _ := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        star_expansion q (π b₀) v x

theorem mixtureSpan_eq_starSpan (q : ℕ) :
    mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q)) =
      Submodule.span K (Set.range (starColumn (K := K) q)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨a,rfl⟩ := algebraicGenerator_expansion q f hf
    exact Submodule.sum_mem _ (fun t ht => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨t,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro f ⟨t,rfl⟩
    exact starColumn_mem q t

end StarModels

section ExactSpan
variable {K : Type} [Field K] [CharZero K]

theorem relation_starColumn (q : ℕ) (t : Fin 27) :
    relation (K := K) q (starColumn q t) = 0 := by
  change (∑ r, (weights r : K) * starColumn q t (representative q r)) = 0
  simp_rw [starColumn_representative]
  exact table_annihilator _ _

theorem relation_eq_zero (q : ℕ) (f : Tensor (JState q) (Fin 3) K)
    (hf : f ∈ mixtureSpan group) : relation q f = 0 := by
  have hle : Submodule.span K (Set.range (starColumn (K := K) q)) ≤
      LinearMap.ker (relation q) := by
    apply Submodule.span_le.mpr
    rintro f ⟨t,rfl⟩
    exact relation_starColumn q t
  rw [mixtureSpan_eq_starSpan] at hf
  exact hle hf

/-- Synthesis from the fifteen columns selected by the inverse certificate. -/
def synthesis (q : ℕ) : (Fin 15 → K) →ₗ[K] Tensor (JState q) (Fin 3) K where
  toFun a := ∑ j, a j • starColumn q (selectedColumns j)
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_smul]

theorem synthesis_mem (q : ℕ) (a : Fin 15 → K) :
    synthesis q a ∈ mixtureSpan group := by
  change (∑ j, a j • starColumn q (selectedColumns j)) ∈ mixtureSpan group
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (starColumn_mem q _))

theorem synthesis_initial (q : ℕ) (a : Fin 15 → K) (i : Fin 15) :
    synthesis q a (representative q i.castSucc) = (Matrix.mulVec (minor (q : K)) a) i := by
  simp only [synthesis,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,starColumn_representative,Matrix.mulVec,
    dotProduct,minor]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

def coefficients (q : ℕ) (f : Tensor (JState q) (Fin 3) K) : Fin 15 → K :=
  Matrix.mulVec (minorInverse q) (fun i => f (representative q i.castSucc))

theorem synthesis_coefficients_initial (q : ℕ) (f : Tensor (JState q) (Fin 3) K)
    (i : Fin 15) :
    synthesis q (coefficients q f) (representative q i.castSucc) =
      f (representative q i.castSucc) := by
  rw [synthesis_initial,coefficients,Matrix.mulVec_mulVec,mul_minorInverse,
    Matrix.one_mulVec]

theorem invariant_ext (q : ℕ) (f g : Tensor (JState q) (Fin 3) K)
    (hf : TensorInvariant group f) (hg : TensorInvariant group g)
    (hinitial : ∀ i : Fin 15, f (representative q i.castSucc) =
      g (representative q i.castSucc))
    (hrel : relation q f = relation q g) : f = g := by
  have hrest : (∑ i : Fin 15, (weights i.castSucc : K) *
      f (representative q i.castSucc)) =
      ∑ i : Fin 15, (weights i.castSucc : K) * g (representative q i.castSucc) := by
    simp_rw [hinitial]
  have hlast : f (representative q (Fin.last 15)) =
      g (representative q (Fin.last 15)) := by
    change (∑ r, (weights r : K) * f (representative q r)) =
      (∑ r, (weights r : K) * g (representative q r)) at hrel
    rw [Fin.sum_univ_castSucc (fun r : Fin 16 => (weights r : K) * f (representative q r)),
      Fin.sum_univ_castSucc (fun r : Fin 16 => (weights r : K) * g (representative q r))] at hrel
    simp only [show weights (Fin.last 15) = 1 from rfl,Int.cast_one,one_mul] at hrel
    rw [hrest] at hrel
    exact add_left_cancel hrel
  have hrep : ∀ r, f (representative q r) = g (representative q r) :=
    Fin.lastCases hlast hinitial
  funext x
  calc
    f x = f (representative q (orbitIndex q x)) :=
      (invariant_iff_orbit_constant q f).mp hf _ _ (by simp)
    _ = g (representative q (orbitIndex q x)) := hrep _
    _ = g x := (invariant_iff_orbit_constant q g).mp hg _ _ (by simp)

/-- An explicit inverse algorithm recovers a signed fifteen-star representation. -/
theorem reconstruction (q : ℕ) (f : Tensor (JState q) (Fin 3) K)
    (hf : TensorInvariant group f) (hrel : relation q f = 0) :
    f = synthesis q (coefficients q f) := by
  apply invariant_ext q f _ hf
    (mixtureSpan_le_fixedSpace group (synthesis_mem q _))
  · intro i
    exact (synthesis_coefficients_initial q f i).symm
  · rw [hrel,relation_eq_zero q _ (synthesis_mem q _)]

/-- The mixture space is exactly the codimension-one subspace of invariant tensors. -/
theorem johnson_membership (q : ℕ) (f : Tensor (JState q) (Fin 3) K) :
    f ∈ mixtureSpan group ↔ TensorInvariant group f ∧ relation q f = 0 := by
  constructor
  · intro hf
    exact ⟨mixtureSpan_le_fixedSpace group hf,relation_eq_zero q f hf⟩
  · rintro ⟨hf,hrel⟩
    rw [reconstruction q f hf hrel]
    exact synthesis_mem q _

/-- Independent coordinates on the sixteen actual permutation orbits. -/
def orbitCoordinates (q : ℕ) :
    (Fin 16 → K) ≃ₗ[K] fixedSpace (I := Fin 3) (K := K) (group (α := Ground q)) where
  toFun a := ⟨fun x => a (orbitIndex q x),by
    rintro g ⟨σ,rfl⟩ x
    change a (orbitIndex q (fun i => statePerm σ (x i))) = a (orbitIndex q x)
    rw [orbitIndex_statePerm]⟩
  invFun f r := f.val (representative q r)
  left_inv a := by funext r; simp
  right_inv f := by
    apply Subtype.ext
    funext x
    exact (invariant_iff_orbit_constant q f.val).mp f.property _ _ (by simp)
  map_add' a b := rfl
  map_smul' c a := rfl

/-- Independent coefficients on fifteen explicit actual star models. -/
def mixtureCoordinates (q : ℕ) :
    (Fin 15 → K) ≃ₗ[K] mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q)) where
  toFun a := ⟨synthesis q a,synthesis_mem q a⟩
  invFun f := coefficients q f.val
  left_inv a := by
    change Matrix.mulVec (minorInverse q)
      (fun i => synthesis q a (representative q i.castSucc)) = a
    simp_rw [synthesis_initial]
    rw [Matrix.mulVec_mulVec,minorInverse_mul,Matrix.one_mulVec]
  right_inv f := by
    apply Subtype.ext
    exact (reconstruction q f.val (mixtureSpan_le_fixedSpace group f.property)
      (relation_eq_zero q f.val f.property)).symm
  map_add' a b := by apply Subtype.ext; exact (synthesis q).map_add a b
  map_smul' c a := by apply Subtype.ext; exact (synthesis q).map_smul c a

theorem johnson_fixed_dimension (q : ℕ) :
    Module.finrank K (fixedSpace (I := Fin 3) (K := K) (group (α := Ground q))) = 16 := by
  rw [← (orbitCoordinates (K := K) q).finrank_eq]
  simpa using (Module.finrank_fintype_fun_eq_card (R := K) (η := Fin 16))

theorem johnson_mixture_dimension (q : ℕ) :
    Module.finrank K (mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q))) = 15 := by
  rw [← (mixtureCoordinates (K := K) q).finrank_eq]
  simpa using (Module.finrank_fintype_fun_eq_card (R := K) (η := Fin 15))

end ExactSpan
end YoungMixtures.Johnson
