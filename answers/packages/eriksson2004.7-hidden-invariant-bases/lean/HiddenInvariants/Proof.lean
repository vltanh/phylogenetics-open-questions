module

public import HiddenInvariants.Model

@[expose] public section

namespace HiddenInvariants

open MvPolynomial

private theorem degree_iff {α : Type*} (p : MvPolynomial α ℂ) (b : ℕ) :
    Degree b p ↔ p.IsHomogeneous b := by
  simp only [Degree, IsHomogeneous, IsWeightedHomogeneous, monDegree,
    Finsupp.degree_eq_weight_one, mem_support_iff]
  exact ⟨fun h _ hm => h _ hm, fun h _ hm => h hm⟩

private theorem image_homogeneous {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    (image P f).IsHomogeneous (e * b) :=
  ((degree_iff _ _).mp hf).eval₂ _ _ (isHomogeneous_C _) (fun i => (degree_iff _ _).mp (hP i))

private theorem coefficient_formula {α : Type*} (P : α → ParamPoly) (f : MvPolynomial α ℂ)
    (row : Parameter →₀ ℕ) : (image P f).coeff row = matrixProduct P f row := by
  have expansion : image P f = ∑ m ∈ f.support, image P (monomial m (f.coeff m)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [expansion, coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp [image, imageMonomial, aeval_def, eval₂_monomial, coeff_C_mul]

theorem coefficient_kernel {α : Type*} (P : α → ParamPoly) {e b : ℕ}
    (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) (hf : Degree b f) :
    image P f = 0 ↔
      ∀ row : Parameter →₀ ℕ, monDegree row = e * b → matrixProduct P f row = 0 := by
  rw [show (image P f = 0) ↔ ∀ row, (image P f).coeff row = 0 by
    constructor
    · intro h row
      simp [h]
    · intro h
      ext row
      simp [h row]]
  simp_rw [← coefficient_formula]
  refine ⟨fun h row _ => h row, fun h row => ?_⟩
  by_cases hs : row ∈ (image P f).support
  · exact h row ((degree_iff _ _).mpr (image_homogeneous P hP f hf) row hs)
  · exact notMem_support_iff.mp hs

theorem by_homogeneous_parts {α : Type*} (P : α → ParamPoly) {e : ℕ}
    (he : 0 < e) (hP : ∀ i, Degree e (P i)) (f : MvPolynomial α ℂ) :
    image P f = 0 ↔ ∀ b : ℕ, image P (degreePart b f) = 0 := by
  classical
  have split_image : image P f =
      ∑ b ∈ Finset.range (f.totalDegree + 1), image P (degreePart b f) := by
    rw [← map_sum]
    exact congrArg (image P) (sum_homogeneousComponent f).symm
  have homogeneous (b : ℕ) : (image P (degreePart b f)).IsHomogeneous (e * b) :=
    image_homogeneous P hP _ ((degree_iff _ _).mpr (homogeneousComponent_isHomogeneous b f))
  refine ⟨?_, fun h => by simp [split_image, h]⟩
  intro hf b
  by_cases hb : b < f.totalDegree + 1
  · ext row
    simp only [AddMonoidAlgebra.coeff_zero]
    by_cases hr : row.degree = e * b
    · have hzero : (image P f).coeff row = 0 := by simp [hf]
      rw [split_image, coeff_sum, Finset.sum_eq_single b] at hzero
      · exact hzero
      · intro k _ hne
        apply notMem_support_iff.mp
        intro hs
        have hk : row.degree = e * k := (degree_iff _ _).mpr (homogeneous k) row hs
        rw [hr] at hk
        exact hne (Nat.eq_of_mul_eq_mul_left he hk.symm)
      · exact fun h => (h (Finset.mem_range.mpr hb)).elim
    · exact notMem_support_iff.mp (fun hs => hr ((degree_iff _ _).mpr (homogeneous b) row hs))
  · have ht : f.totalDegree < b := by omega
    simp [degreePart, homogeneousComponent_eq_zero b f ht]

private theorem coordinate_residual {α : Type*} (G : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial α ℂ)
    (I : Ideal (MvPolynomial α ℂ)) (hX : ∀ i, X i - G (X i) ∈ I)
    (f : MvPolynomial α ℂ) : f - G f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    simpa only [map_add, add_sub_add_comm] using I.add_mem ihf ihg
  | mul_X f i ih =>
    have h₁ := I.mul_mem_right (X i) ih
    have h₂ := I.mul_mem_left (G f) (hX i)
    convert I.add_mem h₁ h₂ using 1
    simp only [map_mul]
    ring

private noncomputable def graphEval {α : Type*} (P : α → ParamPoly) :
    MvPolynomial (Parameter ⊕ α) ℂ →ₐ[ℂ] ParamPoly :=
  aeval (Sum.elim X P)

private theorem image_as_aeval {α : Type*} (P : α → ParamPoly) :
    image P = (aeval P).toRingHom := rfl

private theorem graph_kernel {α : Type*} (P : α → ParamPoly) :
    RingHom.ker (graphEval P).toRingHom = graphIdeal P := by
  let G := (rename (Sum.inl : Parameter → Parameter ⊕ α)).comp (graphEval P)
  have x_in (i : Parameter ⊕ α) : X i - G (X i) ∈ graphIdeal P := by
    cases i with
    | inl i => simp [G, graphEval]
    | inr i =>
      simpa [G, graphEval, graphIdeal] using
        (Ideal.subset_span (s := Set.range (fun i : α => X (Sum.inr i) - rename Sum.inl (P i)))
          (Set.mem_range_self i))
  apply le_antisymm
  · intro f hf
    have hz : graphEval P f = 0 := hf
    simpa [G, hz] using coordinate_residual G (graphIdeal P) x_in f
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have cancel : (graphEval P).comp (rename Sum.inl) = AlgHom.id ℂ ParamPoly := by
      apply algHom_ext
      intro j
      simp [graphEval]
    change graphEval P (X (Sum.inr i) - rename Sum.inl (P i)) = 0
    have comp := DFunLike.congr_fun cancel (P i)
    simpa only [map_sub, graphEval, aeval_X, Sum.elim_inr, sub_eq_zero,
      AlgHom.comp_apply, AlgHom.id_apply] using comp.symm

theorem compressed_graph {α : Type*} (P : α → ParamPoly)
    (keep : Finset α) (c : α → keep → ℂ)
    (expand : ∀ i, image (fun j : keep => P j) (linearExpansion keep c i) = P i)
    (_identity : ∀ j : keep, linearExpansion keep c j = X j) :
    RingHom.ker (image P) = compressedIdeal P keep c := by
  let Q : keep → ParamPoly := fun j => P j
  let expandHom : MvPolynomial α ℂ →ₐ[ℂ] MvPolynomial keep ℂ :=
    aeval (linearExpansion keep c)
  let embed : MvPolynomial keep ℂ →ₐ[ℂ] MvPolynomial α ℂ := rename Subtype.val
  have eval_embed : (aeval P).comp embed = aeval Q := by
    apply algHom_ext
    intro j
    simp [embed, Q]
  have from_graph : (graphEval Q).comp (rename Sum.inr) = aeval Q := by
    apply algHom_ext
    intro j
    simp [graphEval]
  have pass : (aeval Q).comp expandHom = aeval P := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, expandHom, aeval_X]
    exact expand i
  have narrow (f : MvPolynomial keep ℂ) :
      rename Sum.inr f ∈ graphIdeal Q ↔ aeval Q f = 0 := by
    rw [← graph_kernel, RingHom.mem_ker]
    change graphEval Q (rename Sum.inr f) = 0 ↔ aeval Q f = 0
    rw [← AlgHom.comp_apply, from_graph]
  rw [image_as_aeval]
  apply le_antisymm
  · intro f hf
    have hz : aeval P f = 0 := hf
    have x_in (i : α) : X i - (embed.comp expandHom) (X i) ∈ compressedIdeal P keep c := by
      rw [compressedIdeal]
      simpa [expandHom, embed, lift] using (Ideal.subset_span (Set.mem_union_left _
        (Set.mem_range_self (f := fun i : α => X i - lift (linearExpansion keep c i)) i)))
    have difference := coordinate_residual (embed.comp expandHom) _ x_in f
    have hq : aeval Q (expandHom f) = 0 := by
      rw [← AlgHom.comp_apply, pass, hz]
    have extra : embed (expandHom f) ∈ compressedIdeal P keep c :=
      Ideal.subset_span (Set.mem_union_right _ ⟨expandHom f, (narrow _).mpr hq, rfl⟩)
    have both := (compressedIdeal P keep c).add_mem difference extra
    simpa using both
  · apply Ideal.span_le.mpr
    intro f hf
    rcases hf with ⟨i, rfl⟩ | ⟨g, hg, rfl⟩
    · change aeval P (X i - embed (linearExpansion keep c i)) = 0
      have hx : aeval Q (linearExpansion keep c i) = P i := expand i
      rw [map_sub, aeval_X, ← AlgHom.comp_apply, eval_embed, hx, sub_self]
    · change aeval P (embed g) = 0
      rw [← AlgHom.comp_apply, eval_embed]
      exact (narrow g).mp hg

theorem examples_vanish :
    image cherryCoordinates (X (2 : Fin 4) - X (1 : Fin 4)) = 0 ∧
      image starCoordinates hankelCubic = 0 := by
  constructor
  · simp [image, cherryCoordinates]
  · norm_num [image, hankelCubic, starCoordinates]
    ring

theorem direct_homogeneous {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) : Degree e (direct parent τ) := by
  classical
  apply (degree_iff _ _).mpr
  unfold direct
  apply IsHomogeneous.sum
  intro assignment _
  have hm : (∏ v : Vertex e, labelMask τ v (assignment v)).IsHomogeneous 0 := by
    have hmask (v : Vertex e) : (labelMask τ v (assignment v)).IsHomogeneous 0 := by
      unfold labelMask
      split
      · split
        · exact isHomogeneous_one _ _
        · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_one _ _
    simpa using IsHomogeneous.prod Finset.univ
      (fun v : Vertex e => labelMask τ v (assignment v)) (fun _ => 0)
      (fun i _ => hmask i)
  have ht : (∏ edge : Fin e, X (assignment (parent edge), assignment edge.succ) :
      ParamPoly).IsHomogeneous e := by
    simpa using IsHomogeneous.prod Finset.univ
      (fun edge : Fin e => X (assignment (parent edge), assignment edge.succ))
      (fun _ => 1) (fun edge _ => isHomogeneous_X ℂ _)
  simpa using hm.mul ht

theorem direct_support_bound {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) :
    (direct parent τ).support.card ≤ Nat.choose (e + 3) 3 := by
  classical
  let embed : (direct parent τ).support → Sym Parameter e := fun m =>
    ⟨m.val.toMultiset, by
      rw [Finsupp.card_toMultiset]
      exact direct_homogeneous parent τ m.val m.property⟩
  have hinj : Function.Injective embed := by
    intro a b h
    apply Subtype.ext
    ext i
    have eqCounts := congrArg (fun z : Sym Parameter e => z.val.count i) h
    simpa [embed] using eqCounts
  calc
    _ = Fintype.card (direct parent τ).support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Sym Parameter e) := Fintype.card_le_of_injective _ hinj
    _ = _ := by
      rw [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin]
      rw [show 2 * 2 + e - 1 = e + 3 by omega]
      exact Nat.choose_symm_add

theorem direct_ne_zero {e : ℕ} (parent : Parent e)
    {O : Finset (Vertex e)} (τ : ObservedPattern O) : direct parent τ ≠ 0 := by
  classical
  let evaluate : ParamPoly →ₐ[ℂ] ℂ := aeval fun _ => 1
  let consistent (σ : Assignment e) : Prop := ∀ v : O, σ v = τ v
  have weight (σ : Assignment e) :
      evaluate (∏ v, labelMask τ v (σ v)) = if consistent σ then 1 else 0 := by
    by_cases h : consistent σ
    · have all_one : ∀ v : Vertex e, labelMask τ v (σ v) = 1 := by
        intro v
        unfold labelMask
        split
        · rename_i hv
          simp [(h ⟨v, hv⟩).symm]
        · rfl
      simp [h, all_one]
    · have counter : ∃ v : O, σ v ≠ τ v := by
        simpa only [consistent, not_forall] using h
      obtain ⟨v, hv⟩ := counter
      have zero_mask : labelMask τ v (σ v) = 0 := by
        simp [labelMask, v.property, Ne.symm hv]
      rw [Finset.prod_eq_zero (Finset.mem_univ (v : Vertex e)) zero_mask]
      simp [h]
  have sum_eval : evaluate (direct parent τ) =
      ((Finset.univ.filter consistent : Finset (Assignment e)).card : ℂ) := by
    unfold direct
    simp only [map_sum, map_mul, weight]
    have evaluate_X (i : Parameter) : evaluate (X i) = 1 := aeval_X _ _
    simp only [map_prod, evaluate_X, Finset.prod_const_one, mul_one]
    rw [← Finset.sum_filter]
    simp
  let σ₀ : Assignment e := fun v => if h : v ∈ O then τ ⟨v, h⟩ else 0
  have consistent0 : consistent σ₀ := by
    intro v
    simp [σ₀, v.property]
  have positive : 0 < (Finset.univ.filter consistent : Finset (Assignment e)).card :=
    Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, consistent0⟩⟩
  intro h
  rw [h, map_zero] at sum_eval
  exact positive.ne' (by exact_mod_cast sum_eval.symm)

theorem independent_child_sums {V : Type*} [Fintype V] [DecidableEq V] (child : V → Fin 2 → ParamPoly) :
    (∏ v, ∑ i, child v i) = ∑ σ : V → Fin 2, ∏ v, child v (σ v) := by
  classical
  simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 2)) child).symm

end HiddenInvariants
