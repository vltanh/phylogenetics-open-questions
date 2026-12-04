import YoungMixtures.TreeModel
import YoungMixtures.ColorOrbits

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures

section UniformFacts
variable {B C K : Type} [Fintype B] [Field K] [CharZero K]

theorem colorSize_pos (color : B → C) (b : B) : 0 < colorSize color b := by
  letI : Nonempty {s : B // color s = color b} := ⟨⟨b,rfl⟩⟩
  exact Fintype.card_pos

theorem uniform_total [Nonempty B] : ∑ b : B, (uniform b : K) = 1 := by
  have h : (Fintype.card B : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniform, h]

theorem uniform_invariant (G : Subgroup (Equiv.Perm B)) :
    VectorInvariant G (uniform : B → K) := by
  intro g hg b
  rfl

theorem colorUniform_total (color : B → C) (b : B) :
    ∑ s, (colorUniform color b s : K) = 1 := by
  have h : (colorSize color b : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (colorSize_pos color b))
  calc
    _ = (colorSize color b : K) * (1 / (colorSize color b : K)) := by
      simp [colorUniform, colorSize, Fintype.card_subtype, Finset.sum_ite]
    _ = 1 := by field_simp

theorem colorUniform_invariant (color : B → C) (b : B) :
    VectorInvariant (youngGroup color) (colorUniform color b : B → K) := by
  intro g hg s
  have hs : color (g s) = color s := hg s
  simp only [colorUniform, hs]

end UniformFacts

section NonnegativeFacts
variable {B C : Type} [Fintype B]

theorem uniform_pos [Nonempty B] (b : B) : 0 < (uniform b : ℝ) := by
  exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem colorUniform_nonneg (color : B → C) (b s : B) :
    0 ≤ (colorUniform color b s : ℝ) := by
  unfold colorUniform
  split_ifs
  · exact le_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr (colorSize_pos color b)))
  · exact le_rfl

theorem Tree.identityParams_nonnegative (T : Tree) :
    T.NonnegativeParams (B := B) T.identityParams := by
  induction T with
  | leaf => trivial
  | node J fin children ih =>
      intro j
      refine ⟨?_,ih j⟩
      intro b s
      simp only [identityParams]
      split_ifs <;> norm_num

end NonnegativeFacts

/-- A proper copy tree on any nonempty finite leaf set, including the one-leaf case. -/
theorem exists_copy_tree (I : Type) [Fintype I] [Nonempty I] :
    ∃ (T : Tree), Nonempty (T.Leaves ≃ I) ∧ T.Proper := by
  by_cases h : Subsingleton I
  · letI := h
    let i₀ : I := Classical.choice inferInstance
    refine ⟨.leaf,⟨?_⟩,trivial⟩
    exact ⟨fun _ => i₀,fun _ => (),by intro u; cases u; rfl,
      by intro i; exact Subsingleton.elim _ _⟩
  · letI : Nontrivial I := not_subsingleton_iff_nontrivial.mp h
    let T : Tree := .node I inferInstance (fun _ => .leaf)
    refine ⟨T,⟨?_⟩,⟨inferInstance,fun _ => trivial⟩⟩
    exact ⟨fun l => l.1,fun i => ⟨i,()⟩,
      by rintro ⟨i,u⟩; cases u; rfl,by intro i; rfl⟩

section Copy
variable {B C I K : Type} [Fintype B] [Fintype I] [Nonempty I]
  [Field K] [CharZero K]

theorem copy_distribution (T : Tree) (e : T.Leaves ≃ I) (π : B → K)
    (x : I → B) (i₀ : I) :
    T.distribution e π T.identityParams x =
      if ∀ i, x i = x i₀ then π (x i₀) else 0 := by
  unfold Tree.distribution
  simp_rw [Tree.identityParams_conditional]
  by_cases hx : ∀ i, x i = x i₀
  · rw [if_pos hx]
    have hcond (b : B) : (∀ l, b = x (e l)) ↔ b = x i₀ := by
      constructor
      · intro h; simpa using h (e.symm i₀)
      · intro h l; exact h.trans (hx (e l)).symm
    simp only [Function.comp_apply, hcond, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : ¬ ∀ l, b = x (e l) := by
      intro h
      apply hx
      intro i
      have hi := h (e.symm i)
      have h₀ := h (e.symm i₀)
      simpa using hi.symm.trans h₀
    simp [Function.comp_def, hn]

/-- Indicator that one cluster is constant and lies in its specified state color. -/
def clusterFlag (color : B → C) (b : B) (x : I → B) : K :=
  if (∀ i, color (x i) = color b) ∧ (∀ i j, x i = x j) then 1 else 0

/-- Boundary parameters for one colored equality block; every internal vertex has ≥2 children. -/
def cloneModel (color : B → C) (b : B) : Model B I K (youngGroup color) := by
  let T := Classical.choose (exists_copy_tree I)
  let hT := Classical.choose_spec (exists_copy_tree I)
  exact {
    tree := T
    labels := Classical.choice hT.1
    root := colorUniform color b
    params := T.identityParams
    proper := hT.2
    root_invariant := colorUniform_invariant color b
    params_invariant := T.identityParams_invariant _
    root_total := colorUniform_total color b
    params_stochastic := T.identityParams_stochastic }

theorem cloneModel_spectrum (color : B → C) (b : B) (x : I → B) :
    (cloneModel (I := I) (K := K) color b).spectrum x =
      (1 / (colorSize color b : K)) * clusterFlag color b x := by
  let i₀ : I := Classical.choice inferInstance
  let T := Classical.choose (exists_copy_tree I)
  let e : T.Leaves ≃ I := Classical.choice (Classical.choose_spec (exists_copy_tree I)).1
  change T.distribution e (colorUniform color b) T.identityParams x = _
  rw [copy_distribution T e _ x i₀]
  by_cases hx : ∀ i, x i = x i₀
  · have heq : ∀ i j, x i = x j := fun i j => (hx i).trans (hx j).symm
    have hc : (∀ i, color (x i) = color b) ↔ color (x i₀) = color b :=
      ⟨fun h => h i₀,fun h i => (congrArg color (hx i)).trans h⟩
    simp [hx, colorUniform, clusterFlag, heq, hc]
  · have heq : ¬ ∀ i j, x i = x j := fun h => hx (fun i => h i i₀)
    simp [hx, clusterFlag, heq]

theorem cloneModel_nonnegative (color : B → C) (b : B) :
    (cloneModel (I := I) (K := ℝ) color b).Nonnegative := by
  exact ⟨colorUniform_nonneg color b,
    (Classical.choose (exists_copy_tree I)).identityParams_nonnegative⟩

end Copy

namespace Model
section Product
variable {B K J : Type} [Fintype B] [Nonempty B] [Fintype J] [Nonempty J]
  [Field K] [CharZero K] {G : Subgroup (Equiv.Perm B)}
  {I : J → Type} [∀ j, Fintype (I j)]

def relabel {L L' : Type} (M : Model B L K G) (e : L ≃ L') : Model B L' K G :=
  { M with labels := M.labels.trans e }

@[simp] theorem relabel_spectrum {L L' : Type} (M : Model B L K G)
    (e : L ≃ L') (x : L' → B) : (M.relabel e).spectrum x = M.spectrum (x ∘ e) := rfl

/-- Independent products are actual tree distributions. A singleton product reuses
its child tree, so it never inserts an unlabeled degree-one root. -/
def product (M : ∀ j, Model B (I j) K G) : Model B (Sigma I) K G := by
  by_cases hJ : Subsingleton J
  · letI := hJ
    let j₀ : J := Classical.choice inferInstance
    let e : I j₀ ≃ Sigma I := Equiv.ofBijective (Sigma.mk j₀) (by
      constructor
      · intro a b hab; simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hab
      · rintro ⟨j,i⟩
        have hj : j = j₀ := Subsingleton.elim _ _
        subst j
        exact ⟨i,rfl⟩)
    exact (M j₀).relabel e
  · letI : Nontrivial J := not_subsingleton_iff_nontrivial.mp hJ
    let T : Tree := .node J inferInstance (fun j => (M j).tree)
    exact {
      tree := T
      labels := Equiv.sigmaCongrRight (fun j => (M j).labels)
      root := uniform
      params := fun j => (fun _ s => (M j).root s,(M j).params)
      proper := ⟨inferInstance,fun j => (M j).proper⟩
      root_invariant := uniform_invariant G
      params_invariant := fun j => ⟨fun g hg _ s => (M j).root_invariant g hg s,
        (M j).params_invariant⟩
      root_total := uniform_total
      params_stochastic := fun j => ⟨fun _ => (M j).root_total,(M j).params_stochastic⟩ }

theorem product_spectrum (M : ∀ j, Model B (I j) K G) (x : (Sigma I) → B) :
    (product M).spectrum x = ∏ j, (M j).spectrum (fun i => x ⟨j,i⟩) := by
  unfold product
  split
  · rename_i hJ
    letI := hJ
    rw [relabel_spectrum, Fintype.prod_subsingleton _ (Classical.choice inferInstance)]
    rfl
  · change (∑ b, uniform b * ∏ j, (M j).spectrum (fun i => x ⟨j,i⟩)) = _
    rw [← Finset.sum_mul, uniform_total, one_mul]

theorem product_nonnegative (M : ∀ j, Model B (I j) ℝ G)
    (hM : ∀ j, (M j).Nonnegative) : (product M).Nonnegative := by
  unfold product
  split
  · rename_i hJ
    exact hM _
  · exact ⟨fun b => le_of_lt (uniform_pos b),fun j => ⟨fun _ s => (hM j).1 s,(hM j).2⟩⟩

end Product
end Model

section Flags
variable {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C]
  [Fintype I] [Nonempty I] [Field K] [CharZero K]

abbrev Used (w : I → B) := Set.range w
abbrev Fiber (w : I → B) (b : Used w) := {i : I // w i = b.val}

instance usedNonempty (w : I → B) : Nonempty (Used w) :=
  ⟨⟨w (Classical.choice inferInstance),⟨_,rfl⟩⟩⟩
instance fiberNonempty (w : I → B) (b : Used w) : Nonempty (Fiber w b) := by
  obtain ⟨i,hi⟩ := b.property
  exact ⟨⟨i,hi⟩⟩

def fiberLabels (w : I → B) : (Sigma (Fiber w)) ≃ I :=
  Equiv.sigmaSubtypeFiberEquiv w (fun b => b ∈ Set.range w) (fun i => ⟨i,rfl⟩)

def flagScale (color : B → C) (w : I → B) : K :=
  ∏ b : Used w, 1 / (colorSize color b.val : K)

def flagModel (color : B → C) (w : I → B) : Model B I K (youngGroup color) :=
  (Model.product (fun b : Used w => cloneModel (I := Fiber w b) color b.val)).relabel
    (fiberLabels w)

theorem flagScale_ne_zero (color : B → C) (w : I → B) :
    (flagScale color w : K) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (colorSize_pos color b.val)))

theorem clusters_iff_pattern (color : B → C) (w x : I → B) :
    (∀ b : Used w,
      (∀ i : Fiber w b, color (x i.val) = color b.val) ∧
      (∀ i j : Fiber w b, x i.val = x j.val)) ↔ pattern color w ≤ pattern color x := by
  rw [pattern_le_iff]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      exact ((h ⟨w i,⟨i,rfl⟩⟩).1 ⟨i,rfl⟩).symm
    · intro i j hij
      exact (h ⟨w i,⟨i,rfl⟩⟩).2 ⟨i,rfl⟩ ⟨j,hij.symm⟩
  · rintro ⟨hc,he⟩ b
    refine ⟨?_,?_⟩
    · intro i
      exact (hc i.val).symm.trans (congrArg color i.property)
    · intro i j
      exact he _ _ (i.property.trans j.property.symm)

theorem flagModel_spectrum (color : B → C) (w : I → B) :
    (flagModel (K := K) color w).spectrum =
      (flagScale color w : K) • flag color (pattern color w) := by
  funext x
  rw [flagModel, Model.relabel_spectrum, Model.product_spectrum]
  simp_rw [cloneModel_spectrum]
  rw [Finset.prod_mul_distrib]
  let P (b : Used w) :=
    (∀ i : Fiber w b, color (x i.val) = color b.val) ∧
      (∀ i j : Fiber w b, x i.val = x j.val)
  change (flagScale color w : K) * (∏ b : Used w, if P b then (1 : K) else 0) =
    (flagScale color w : K) * flag color (pattern color w) x
  have eqPattern : (∀ b, P b) ↔ pattern color w ≤ pattern color x :=
    clusters_iff_pattern color w x
  congr 1
  by_cases hp : pattern color w ≤ pattern color x
  · have hc := eqPattern.mpr hp
    calc
      _ = ∏ _b : Used w, (1 : K) := Finset.prod_congr rfl (fun b _ => ite_eq_left (hc b))
      _ = 1 := Finset.prod_const_one
      _ = _ := by simp [flag, hp]
  · obtain ⟨b, hb⟩ := not_forall.mp (fun h => hp (eqPattern.mp h))
    trans (0 : K)
    · apply Finset.prod_eq_zero (Finset.mem_univ b)
      exact ite_eq_right hb
    · simp [flag, hp]


theorem flagModel_nonnegative (color : B → C) (w : I → B) :
    (flagModel (K := ℝ) color w).Nonnegative :=
  Model.product_nonnegative _ (fun b => cloneModel_nonnegative color b.val)

theorem Model.spectrum_mem_mixtureSpan {G : Subgroup (Equiv.Perm B)}
    (M : Model B I K G) : M.spectrum ∈ mixtureSpan G := by
  apply Submodule.subset_span
  exact ⟨M.tree,M.labels,M.root,M.params,M.proper,M.root_invariant,M.params_invariant,rfl⟩

theorem flags_mem_mixtureSpan (color : B → C) (p : Pattern (I := I) color) :
    flag (K := K) color p ∈ mixtureSpan (youngGroup color) := by
  obtain ⟨w,hw⟩ := p.property
  have hp : pattern color w = p := Subtype.ext hw
  subst p
  have h := (flagModel (K := K) color w).spectrum_mem_mixtureSpan
  rw [flagModel_spectrum] at h
  have hh := (mixtureSpan (I := I) (K := K) (youngGroup color)).smul_mem
    (flagScale color w)⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ (flagScale_ne_zero (K := K) color w), one_smul] using hh

/-- Every colored flag is a nonzero multiple of an actual normalized tree spectrum. -/
theorem flag_realized (color : B → C) (p : Pattern (I := I) color) :
    ∃ (M : Model B I K (youngGroup color)) (a : K),
      a ≠ 0 ∧ M.spectrum = a • flag color p := by
  obtain ⟨w,hw⟩ := p.property
  have hp : pattern color w = p := Subtype.ext hw
  subst p
  exact ⟨flagModel color w,flagScale color w,flagScale_ne_zero color w,
    flagModel_spectrum color w⟩

theorem flag_realized_nonnegative (color : B → C) (p : Pattern (I := I) color) :
    ∃ (M : Model B I ℝ (youngGroup color)) (a : ℝ),
      0 < a ∧ M.Nonnegative ∧ M.spectrum = a • flag color p := by
  obtain ⟨w,hw⟩ := p.property
  have hp : pattern color w = p := Subtype.ext hw
  subst p
  refine ⟨flagModel color w,flagScale color w,?_,flagModel_nonnegative color w,
    flagModel_spectrum color w⟩
  apply Finset.prod_pos
  intro b hb
  exact one_div_pos.mpr (Nat.cast_pos.mpr (colorSize_pos color b.val))

end Flags

end YoungMixtures
