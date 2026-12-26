import YoungMixtures.JohnsonWitness

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson
set_option maxHeartbeats 3000000

/-- The orbital valency is defined as an actual row sum; no formula is assumed. -/
def rowSize (q : ℕ) (r : Fin 3) : ℝ :=
  ∑ b, orbital r (edge q 0 1 (by decide)) b

theorem orbital_nonnegative (q : ℕ) (r : Fin 3) (a b : JState q) :
    0 ≤ orbital (K := ℝ) r a b := by
  simp only [orbital]
  split_ifs <;> norm_num

theorem rowSize_positive (q : ℕ) (r : Fin 3) : 0 < rowSize q r := by
  have hfirst : (referencePair q r).1 = edge q 0 1 (by decide) := by
    fin_cases r <;> rfl
  have hover : overlap (edge q 0 1 (by decide)) (referencePair q r).2 = r := by
    rw [← hfirst]
    exact overlap_referencePair q r
  have hle := Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset (JState q))) =>
      orbital_nonnegative q r (edge q 0 1 (by decide)) b)
    (Finset.mem_univ (referencePair q r).2)
  have hentry : orbital (K := ℝ) r (edge q 0 1 (by decide)) (referencePair q r).2 = 1 := by
    simp [orbital,hover]
  rw [hentry] at hle
  exact lt_of_lt_of_le zero_lt_one hle

theorem rowSize_sum (q : ℕ) (r : Fin 3) (a : JState q) :
    (∑ b, orbital (K := ℝ) r a b) = rowSize q r := by
  obtain ⟨g,hg,hga⟩ := transitive (edge q 0 1 (by decide)) a
  calc
    _ = ∑ b, orbital (K := ℝ) r (g (edge q 0 1 (by decide))) (g b) := by
      rw [hga]
      exact (Equiv.sum_comp g _).symm
    _ = _ := by
      unfold rowSize
      apply Finset.sum_congr rfl
      intro b hb
      exact orbital_invariant r g hg _ b

def stochasticOrbital (q : ℕ) (r : Fin 3) : Matrix (JState q) (JState q) ℝ :=
  fun a b => orbital r a b / rowSize q r

theorem stochasticOrbital_invariant (q : ℕ) (r : Fin 3) :
    MatrixInvariant group (stochasticOrbital q r) := by
  intro g hg a b
  simp only [stochasticOrbital,orbital_invariant r g hg a b]

theorem stochasticOrbital_total (q : ℕ) (r : Fin 3) (a : JState q) :
    (∑ b, stochasticOrbital q r a b) = 1 := by
  simp only [stochasticOrbital,← Finset.sum_div,rowSize_sum]
  exact div_self (ne_of_gt (rowSize_positive q r))

def starModel (q : ℕ) (t : Fin 27) : Model (JState q) (Fin 3) ℝ group where
  tree := starTree
  labels := starLabels
  root := uniform
  params := fun i => (stochasticOrbital q (columns t i),())
  proper := ⟨inferInstance,fun _ => trivial⟩
  root_invariant := uniform_invariant _
  params_invariant := fun i => ⟨stochasticOrbital_invariant q _,trivial⟩
  root_total := uniform_total
  params_stochastic := fun i => ⟨stochasticOrbital_total q _,trivial⟩

theorem starModel_nonnegative (q : ℕ) (t : Fin 27) : (starModel q t).Nonnegative := by
  constructor
  · intro b
    have hp : (0 : ℝ) < uniform b := uniform_pos b
    simpa only [starModel] using le_of_lt hp
  · intro i
    refine ⟨?_, trivial⟩
    intro a b
    have hnum := orbital_nonnegative q (columns t i) a b
    have hden := le_of_lt (rowSize_positive q (columns t i))
    simpa only [starModel, stochasticOrbital] using div_nonneg hnum hden

def starScale (q : ℕ) (t : Fin 27) : ℝ :=
  (Fintype.card (JState q) : ℝ)⁻¹ * ∏ i, (rowSize q (columns t i))⁻¹

private theorem normalized_star_scale_positive (A : Type) [Fintype A] [Nonempty A]
    (v : Fin 3 → ℝ) (h : ∀ i, 0 < v i) :
    (0 : ℝ) < (Fintype.card A : ℝ)⁻¹ * ∏ i : Fin 3, (v i)⁻¹ := by
  apply mul_pos
  · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · exact Finset.prod_pos (fun i _ => inv_pos.mpr (h i))

theorem starScale_positive (q : ℕ) (t : Fin 27) : (0 : ℝ) < starScale q t := by
  unfold starScale
  with_reducible
    exact normalized_star_scale_positive (JState q)
      (fun i => rowSize q (columns t i)) (fun i => rowSize_positive q (columns t i))

theorem starModel_spectrum (q : ℕ) (t : Fin 27) :
    (starModel q t).spectrum = starScale q t • starColumn q t := by
  funext x
  calc
    _ = ∑ h, (Fintype.card (JState q) : ℝ)⁻¹ *
        ∏ i, orbital (columns t i) h (x i) * (rowSize q (columns t i))⁻¹ := by
      simp [Model.spectrum,starModel,Tree.distribution,Tree.conditional,
        starTree,starLabels,stochasticOrbital,uniform,div_eq_mul_inv,mul_ite,Function.comp_def]
      <;> rfl
    _ = _ := by
      simp only [starScale,starColumn,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      ring

private theorem span_of_rescaled_model {B I : Type} [Fintype B] [Nonempty B] [Fintype I]
    {G : Subgroup (Equiv.Perm B)} (M : Model B I ℝ G) (hM : M.Nonnegative)
    (a : ℝ) (ha : 0 < a) (f : Tensor B I ℝ) (h : M.spectrum = a • f) :
    f ∈ positiveSpan G := by
  have hp := M.nonnegative_mem_positiveSpan hM
  rw [h] at hp
  have hscale := (positiveSpan (I := I) G).smul_mem a⁻¹ hp
  simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul] using hscale

theorem starColumn_mem_positiveSpan (q : ℕ) (t : Fin 27) :
    starColumn (K := ℝ) q t ∈ positiveSpan group := by
  with_reducible
    exact span_of_rescaled_model (B := JState q) (I := Fin 3)
      (starModel q t) (starModel_nonnegative q t) (starScale q t) (starScale_positive q t)
      (starColumn q t) (starModel_spectrum q t)

/-- Restricting every root and edge parameter to be strictly positive leaves the span unchanged. -/
theorem johnson_positiveSpan_eq_mixtureSpan (q : ℕ) :
    positiveSpan (I := Fin 3) (group (α := Ground q)) = mixtureSpan group := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨T,e,π,θ,hT,hπ,hθ,hπpos,hπtot,hθpos,hθsto,rfl⟩
    exact Submodule.subset_span ⟨T,e,π,θ,hT,hπ,hθ,rfl⟩
  · rw [mixtureSpan_eq_starSpan]
    apply Submodule.span_le.mpr
    rintro f ⟨t,rfl⟩
    exact starColumn_mem_positiveSpan q t

theorem johnson_positive_dimension (q : ℕ) :
    Module.finrank ℝ (positiveSpan (I := Fin 3) (group (α := Ground q))) = 15 := by
  rw [johnson_positiveSpan_eq_mixtureSpan]
  exact johnson_mixture_dimension q

/-- The source's stochastic mixtures use arbitrary real coefficients of total one. -/
theorem johnson_positive_affine (q : ℕ) (f : Tensor (JState q) (Fin 3) ℝ) :
    PositiveAffineCombination group f ↔
      TensorInvariant group f ∧ relation q f = 0 ∧ mass f = 1 := by
  constructor
  · rintro ⟨n,a,p,hp,ha,rfl⟩
    have hs : (∑ i, a i • p i) ∈ positiveSpan group := by
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hp i))
    rw [johnson_positiveSpan_eq_mixtureSpan] at hs
    have hh := (johnson_membership q _).mp hs
    refine ⟨hh.1,hh.2,?_⟩
    have hm : ∀ i, mass (p i) = 1 := fun i => positiveGenerator_mass (hp i)
    simpa only [map_sum,map_smul,smul_eq_mul,hm,mul_one] using ha
  · rintro ⟨hf,hrel,hm⟩
    have hs : f ∈ positiveSpan group := by
      rw [johnson_positiveSpan_eq_mixtureSpan]
      exact (johnson_membership q f).mpr ⟨hf,hrel⟩
    obtain ⟨n,a,p,hp⟩ := Submodule.mem_span_set'.mp hs
    refine ⟨n,a,fun i => (p i).val,fun i => (p i).property,?_,hp⟩
    have h := congrArg (mass (B := JState q) (I := Fin 3) (K := ℝ)) hp
    have hpm : ∀ i, mass (p i).val = 1 := fun i => positiveGenerator_mass (p i).property
    simpa only [map_sum,map_smul,smul_eq_mul,hpm,mul_one,hm] using h

end YoungMixtures.Johnson
