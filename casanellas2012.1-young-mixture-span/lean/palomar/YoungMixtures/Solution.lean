import YoungMixtures.Affine
import YoungMixtures.JohnsonPositive
import YoungMixtures.JohnsonAutomorphisms

/-! Generated source proofs with identical target signatures.
Do not import Challenge. These drafts have not been compiled. -/

noncomputable section

namespace YoungMixturesChallenge

open YoungMixtures
open YoungMixtures.Johnson
open scoped BigOperators Classical

theorem pattern_eq_iff_young_orbit {B C I : Type} [Fintype B] [Fintype C] [Fintype I] (color : B → C) (w x : I → B) :
    pattern color w = pattern color x ↔
      ∃ g : Equiv.Perm B, g ∈ youngGroup color ∧ g ∘ w = x := by
  exact YoungMixtures.pattern_eq_iff_young_orbit color w x

theorem invariant_iff_pattern_constant {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K] (color : B → C) (p : Tensor B I K) :
    TensorInvariant (youngGroup color) p ↔
      ∀ w x, pattern color w = pattern color x → p w = p x := by
  exact YoungMixtures.invariant_iff_pattern_constant color p

theorem flag_atom_expansion {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K] (color : B → C) (p : Pattern (I := I) color) :
    flag (K := K) color p = ∑ q ∈ Finset.univ.filter (fun q => p ≤ q), atom color q := by
  exact YoungMixtures.flag_atom_expansion color p

theorem atom_from_flag {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K] (color : B → C) (p : Pattern (I := I) color) :
    atom (K := K) color p = flag color p -
      ∑ q ∈ Finset.univ.filter (fun q => p < q), atom color q := by
  exact YoungMixtures.atom_from_flag color p

theorem atoms_linearIndependent {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K] (color : B → C) :
    LinearIndependent K (atom (K := K) (I := I) color) := by
  exact YoungMixtures.atoms_linearIndependent color

theorem invariant_atom_expansion {B C I K : Type} [Fintype B] [Fintype C] [Fintype I] [Field K] (color : B → C) (f : Tensor B I K)
    (hf : TensorInvariant (youngGroup color) f)
    (rep : Pattern (I := I) color → (I → B)) (hrep : ∀ p, pattern color (rep p) = p) :
    f = ∑ p, f (rep p) • atom color p := by
  exact YoungMixtures.invariant_atom_expansion color f hf rep hrep

theorem distribution_invariant {B K : Type} [Fintype B] [CommSemiring K] {I : Type} (G : Subgroup (Equiv.Perm B))
    (T : Tree) (e : T.Leaves ≃ I) (π : B → K) (θ : T.Params B K)
    (hπ : VectorInvariant G π) (hθ : T.InvariantParams G θ) :
    TensorInvariant G (T.distribution e π θ) := by
  exact YoungMixtures.Tree.distribution_invariant G T e π θ hπ hθ

theorem proper_edge_bound (T : Tree) (hT : T.Proper) :
    T.edgeCount + 2 ≤ 2 * Fintype.card T.Leaves := by
  exact YoungMixtures.Tree.proper_edge_bound T hT

theorem flag_realized {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] [Field K] [CharZero K] (color : B → C) (p : Pattern (I := I) color) :
    ∃ (M : Model B I K (youngGroup color)) (a : K),
      a ≠ 0 ∧ M.spectrum = a • flag color p := by
  exact YoungMixtures.flag_realized color p

theorem flag_realized_nonnegative {B C I : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] (color : B → C) (p : Pattern (I := I) color) :
    ∃ (M : Model B I ℝ (youngGroup color)) (a : ℝ),
      0 < a ∧ M.Nonnegative ∧ M.spectrum = a • flag color p := by
  exact YoungMixtures.flag_realized_nonnegative color p

theorem young_mixtureSpan_eq_fixedSpace {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] [Field K] [CharZero K] (color : B → C) :
    mixtureSpan (I := I) (K := K) (youngGroup color) = fixedSpace (youngGroup color) := by
  exact YoungMixtures.young_mixtureSpan_eq_fixedSpace color

theorem mixtureSpan_membership {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] [Field K] [CharZero K] (color : B → C) (f : Tensor B I K) :
    f ∈ mixtureSpan (youngGroup color) ↔
      ∀ x y, pattern color x = pattern color y → f x = f y := by
  exact YoungMixtures.mixtureSpan_membership color f

theorem young_mixture_dimension {B C I K : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] [Field K] [CharZero K] (color : B → C) :
    Module.finrank K (mixtureSpan (I := I) (K := K) (youngGroup color)) =
      Fintype.card (Pattern (I := I) color) := by
  exact YoungMixtures.young_mixture_dimension color

theorem positive_model_representation {B I : Type} [Fintype B] [Nonempty B] [Fintype I] {G : Subgroup (Equiv.Perm B)}
    (M : Model B I ℝ G) (hM : M.Nonnegative) :
    ∃ (N : ℕ), N ≤ 2 * Fintype.card I ∧
      ∃ (a : Fin N → ℝ) (P : Fin N → Model B I ℝ G),
        (∀ i, (P i).tree = M.tree) ∧ (∀ i, (P i).Positive) ∧
          M.spectrum = ∑ i, a i • (P i).spectrum := by
  exact YoungMixtures.positive_model_representation M hM

theorem young_positiveSpan_eq_fixedSpace {B C I : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] (color : B → C) :
    positiveSpan (I := I) (youngGroup color) = fixedSpace (youngGroup color) := by
  exact YoungMixtures.young_positiveSpan_eq_fixedSpace color

theorem young_positive_dimension {B C I : Type} [Fintype B] [Nonempty B] [Fintype C] [Fintype I] [Nonempty I] (color : B → C) :
    Module.finrank ℝ (positiveSpan (I := I) (youngGroup color)) =
      Fintype.card (Pattern (I := I) color) := by
  exact YoungMixtures.young_positive_dimension color

theorem distribution_total {B K : Type} [Fintype B] [CommSemiring K] {I : Type} [Fintype I] (T : Tree) (e : T.Leaves ≃ I)
    (π : B → K) (θ : T.Params B K) (hπ : ∑ b, π b = 1)
    (hθ : T.StochasticParams θ) : ∑ x : I → B, T.distribution e π θ x = 1 := by
  exact YoungMixtures.Tree.distribution_total T e π θ hπ hθ

theorem young_positive_affine {B C I : Type} [Fintype B] [Nonempty B]
    [Fintype C] [Fintype I] [Nonempty I] (color : B → C) (f : Tensor B I ℝ) :
    PositiveAffineCombination (youngGroup color) f ↔
      TensorInvariant (youngGroup color) f ∧ mass f = 1 := by
  exact YoungMixtures.young_positive_affine color f

theorem threeOne_mixtureSpan {I K : Type} [Fintype I] [Nonempty I] [Field K] [CharZero K] :
    mixtureSpan (I := I) (K := K) (youngGroup threeOneColor) =
      fixedSpace (youngGroup threeOneColor) := by
  exact YoungMixtures.threeOne_mixtureSpan

theorem twoTwo_mixtureSpan {I K : Type} [Fintype I] [Nonempty I] [Field K] [CharZero K] :
    mixtureSpan (I := I) (K := K) (youngGroup twoTwoColor) =
      fixedSpace (youngGroup twoTwoColor) := by
  exact YoungMixtures.twoTwo_mixtureSpan

theorem three_leaf_star {B K : Type} [Fintype B] [CommSemiring K] (G : Subgroup (Equiv.Perm B)) (T : Tree)
    (hT : T.Proper) (hcard : Fintype.card T.Leaves = 3)
    (θ : T.Params B K) (hθ : T.InvariantParams G θ) (c : K) :
    ∃ A : T.Leaves → Matrix B B K,
      (∀ l, MatrixInvariant G (A l)) ∧
      ∀ x, T.distribution (Equiv.refl _) (fun _ => c) θ x = ∑ s, c * ∏ l, A l s (x l) := by
  exact YoungMixtures.Tree.three_leaf_star G T hT hcard θ hθ c

theorem johnson_two_closed (q : ℕ) (σ : Equiv.Perm (JState q))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b) :
    ∃ g : Equiv.Perm (Ground q), statePerm g = σ := by
  exact YoungMixtures.Johnson.johnson_two_closed q σ hσ

theorem johnson_pair_orbit_closed (q : ℕ) (σ : Equiv.Perm (JState q))
    (hσ : ∀ a b : JState q, ∃ g ∈ group, g a = σ a ∧ g b = σ b) : σ ∈ group := by
  exact YoungMixtures.Johnson.johnson_pair_orbit_closed q σ hσ

theorem johnson_membership {K : Type} [Field K] [CharZero K] (q : ℕ) (f : Tensor (JState q) (Fin 3) K) :
    f ∈ mixtureSpan group ↔ TensorInvariant group f ∧ relation q f = 0 := by
  exact YoungMixtures.Johnson.johnson_membership q f

theorem johnson_fixed_dimension {K : Type} [Field K] [CharZero K] (q : ℕ) :
    Module.finrank K (fixedSpace (I := Fin 3) (K := K) (group (α := Ground q))) = 16 := by
  exact YoungMixtures.Johnson.johnson_fixed_dimension q

theorem johnson_mixture_dimension {K : Type} [Field K] [CharZero K] (q : ℕ) :
    Module.finrank K (mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q))) = 15 := by
  exact YoungMixtures.Johnson.johnson_mixture_dimension q

theorem johnson_mixture_ne_fixed {K : Type} [Field K] [CharZero K] (q : ℕ) :
    mixtureSpan (I := Fin 3) (K := K) (group (α := Ground q)) ≠ fixedSpace group := by
  exact YoungMixtures.Johnson.johnson_mixture_ne_fixed q

theorem positive_probability_counterexample (q : ℕ) :
    ∃ f : Tensor (JState q) (Fin 3) ℝ,
      TensorInvariant group f ∧ (∀ x, 0 < f x) ∧ mass f = 1 ∧
        f ∉ mixtureSpan group := by
  exact YoungMixtures.Johnson.positive_probability_counterexample q

theorem johnson_positiveSpan_eq_mixtureSpan (q : ℕ) :
    positiveSpan (I := Fin 3) (group (α := Ground q)) = mixtureSpan group := by
  exact YoungMixtures.Johnson.johnson_positiveSpan_eq_mixtureSpan q

theorem johnson_positive_dimension (q : ℕ) :
    Module.finrank ℝ (positiveSpan (I := Fin 3) (group (α := Ground q))) = 15 := by
  exact YoungMixtures.Johnson.johnson_positive_dimension q

theorem johnson_positive_affine (q : ℕ) (f : Tensor (JState q) (Fin 3) ℝ) :
    PositiveAffineCombination group f ↔
      TensorInvariant group f ∧ relation q f = 0 ∧ mass f = 1 := by
  exact YoungMixtures.Johnson.johnson_positive_affine q f

end YoungMixturesChallenge
