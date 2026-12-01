module
public import StarRefinement.MetricColumns
public import StarRefinement.Averages
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

abbrev rowFiber (g : Fin k → Option (Fin h)) (a : Option (Fin h)) := {i : Fin k // g i = a}

theorem fiber_card (g : Fin k → Option (Fin h)) (a : Option (Fin h)) :
    Fintype.card (rowFiber g a) = multiplicity g a := by
  classical
  simp [rowFiber,multiplicity,Fintype.card_subtype]

def fiberMatrix (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (a b : Option (Fin h)) := ∑ i : rowFiber g a,∑ j : rowFiber g b,M i.val j.val

theorem fiber_matrix_total (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ) :
    (∑ a,∑ b,fiberMatrix g M a b) = ∑ i,∑ j,M i j := by
  classical
  symm
  calc
    _ = ∑ a,∑ i : rowFiber g a,∑ j,M i.val j := (Fintype.sum_fiberwise g _).symm
    _ = ∑ a,∑ i : rowFiber g a,∑ b,∑ j : rowFiber g b,M i.val j.val := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      exact (Fintype.sum_fiberwise g _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      rfl

theorem fiber_matrix_symm (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (symm : ∀ i j,M i j = M j i) (a b : Option (Fin h)) : fiberMatrix g M a b = fiberMatrix g M b a := by
  unfold fiberMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact symm i.val j.val

theorem fiber_matrix_nonneg (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (positive : ∀ i j,0 ≤ M i j) (a b : Option (Fin h)) : 0 ≤ fiberMatrix g M a b := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact positive i.val j.val

theorem matrix_empty_decomposition (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (K : Fin h → ℝ) (symm : ∀ i j,M i j = M j i)
    (empty : ∀ i,g i = none → ∀ j,g j = none → M i j = 0)
    (cross : ∀ i,g i = none → ∀ a j,g j = some a → M i j = K a) :
    (∑ i,∑ j,M i j) =
      2*((multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*K a)+
      ∑ a : Fin h,∑ b : Fin h,fiberMatrix g M (some a) (some b) := by
  classical
  have zero : fiberMatrix g M none none = 0 := by
    simp only [fiberMatrix]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact empty i.val i.property j.val j.property
  have noneSome (a : Fin h) : fiberMatrix g M none (some a) =
      (multiplicity g none:ℝ)*(multiplicity g (some a):ℝ)*K a := by
    calc
      _ = ∑ _i : rowFiber g none,∑ _j : rowFiber g (some a),K a := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact cross i.val i.property a j.val j.property
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,fiber_card];ring
  have crossSum : (∑ a,fiberMatrix g M none (some a)) =
      (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*K a := by
    simp only [noneSome,mul_assoc,← Finset.mul_sum]
  have reverseSum : (∑ a,fiberMatrix g M (some a) none) =
      (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*K a := by
    simp_rw [fiber_matrix_symm g M symm (some _) none]
    exact crossSum
  rw [← fiber_matrix_total g M,Fintype.sum_option]
  simp only [Fintype.sum_option,zero,zero_add,Finset.sum_add_distrib,crossSum,reverseSum]
  ring

def representativeValue (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (r : ∀ a : Fin h,rowFiber g (some a)) :=
  ∑ a : Fin h,∑ b : Fin h,if a < b then
    (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val else 0

theorem average_representative_value (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (covered : ∀ a,∃ i,g i = some a) (symm : ∀ i j,M i j = M j i) (diag : ∀ i,M i i = 0) :
    2*finiteAverage (representativeValue g M) =
      ∑ a : Fin h,∑ b : Fin h,if a ≠ b then fiberMatrix g M (some a) (some b) else 0 := by
  classical
  letI : ∀ a : Fin h,Nonempty (rowFiber g (some a)) := fun a =>
    ⟨⟨Classical.choose (covered a),Classical.choose_spec (covered a)⟩⟩
  have avgPair (a b : Fin h) :
      finiteAverage (fun r : ∀ a : Fin h,rowFiber g (some a) =>
        (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val) =
      if a ≠ b then fiberMatrix g M (some a) (some b) else 0 := by
    by_cases different : a ≠ b
    · rw [if_pos different,average_mul,average_two_coordinates (fun a => rowFiber g (some a)) a b different (fun x y => M x.val y.val)]
      rw [← fiber_card g (some a),← fiber_card g (some b)]
      calc
        _ = (Fintype.card (rowFiber g (some a)):ℝ)*
            finiteAverage (fun x : rowFiber g (some a) =>
              (Fintype.card (rowFiber g (some b)):ℝ)*finiteAverage (fun y : rowFiber g (some b) => M x.val y.val)) := by
          rw [average_mul]
          ring
        _ = (Fintype.card (rowFiber g (some a)):ℝ)*
            finiteAverage (fun x : rowFiber g (some a) => ∑ y : rowFiber g (some b),M x.val y.val) := by
          congr 1
          apply congrArg finiteAverage
          funext x
          exact card_mul_average _
        _ = _ := by rw [card_mul_average];rfl
    · have same : a = b := by simpa using different
      subst b
      simp [diag,finiteAverage]
  have point (r : ∀ a : Fin h,rowFiber g (some a)) :
      2*representativeValue g M r = ∑ a : Fin h,∑ b : Fin h,
        (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val := by
    have eq := ordered_pair_sum
      (fun a b => (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val)
      (fun a b => by rw [symm (r a).val (r b).val];ring) (fun a => by simp [diag])
    exact eq.symm
  calc
    _ = finiteAverage (fun r => 2*representativeValue g M r) := (average_mul 2 _).symm
    _ = finiteAverage (fun r : ∀ a : Fin h,rowFiber g (some a) => ∑ a : Fin h,∑ b : Fin h,
        (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val) := by
      apply congrArg finiteAverage
      funext r
      exact point r
    _ = ∑ a : Fin h,∑ b : Fin h,finiteAverage (fun r : ∀ a : Fin h,rowFiber g (some a) =>
        (multiplicity g (some a):ℝ)*multiplicity g (some b)*M (r a).val (r b).val) := by
      rw [average_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [average_sum]
    _ = _ := Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => avgPair a b))

theorem representative_le_matrix (g : Fin k → Option (Fin h)) (M : Fin k → Fin k → ℝ)
    (K : Fin h → ℝ) (covered : ∀ a,∃ i,g i = some a)
    (symm : ∀ i j,M i j = M j i) (diag : ∀ i,M i i = 0) (positive : ∀ i j,0 ≤ M i j)
    (empty : ∀ i,g i = none → ∀ j,g j = none → M i j = 0)
    (cross : ∀ i,g i = none → ∀ a j,g j = some a → M i j = K a) :
    ∃ r : ∀ a : Fin h,rowFiber g (some a),
      representativeValue g M r ≤ (∑ i,∑ j,if i < j then M i j else 0)-
        (multiplicity g none:ℝ)*∑ a,(multiplicity g (some a):ℝ)*K a := by
  classical
  letI : ∀ a : Fin h,Nonempty (rowFiber g (some a)) := fun a =>
    ⟨⟨Classical.choose (covered a),Classical.choose_spec (covered a)⟩⟩
  have avg := average_representative_value g M covered symm diag
  have cut : (∑ a : Fin h,∑ b : Fin h,if a ≠ b then fiberMatrix g M (some a) (some b) else 0) ≤
      ∑ a : Fin h,∑ b : Fin h,fiberMatrix g M (some a) (some b) := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    split
    · exact le_refl _
    · exact fiber_matrix_nonneg g M positive _ _
  have total := matrix_empty_decomposition g M K symm empty cross
  have ordered := ordered_pair_sum M symm diag
  apply exists_le_average
  linarith

end StarRefinement
