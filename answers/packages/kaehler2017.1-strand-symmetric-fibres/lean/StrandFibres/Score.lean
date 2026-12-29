module

public import StrandFibres.ScoreDefs
public import StrandFibres.Canopy

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

theorem evaluate_bijective {B : Table ι} (hB : RowIndependent B) :
    Function.Bijective (evaluateRows B) := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := evaluateRows B
      map_add' := by intros; ext j; simp [evaluateRows,mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; ext j; simp [evaluateRows,Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective f := fun _ _ h => flow_columns hB (congrFun h)
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem joint_rows (p : ι → ℝ) (A B : Table ι) (v : ι → ℝ) :
    evaluateRows (joint p A B) v = flow (fun i => p i * evaluateRows B v i) A := by
  funext j
  simp only [evaluateRows,joint,observation,flow,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `thm:observable` A linear system on the joint table gives the intensity of the ancestral marginal. -/
theorem solve_contrast (c : Equiv.Perm ι) (p : ι → ℝ) (A B : Table ι)
    (hp : ∀ i, 0 < p i) (ha : Regular A) (hb : Regular B)
    (sa : SymmetricUnder c A) (sb : SymmetricUnder c B) :
    (∃! v, contrastSystem c (joint p A B) v) ∧
      ∀ v, contrastSystem c (joint p A B) v → observedScore (joint p A B) v = intensity c p := by
  have he : contrasted c (joint p A B) = joint (p ∘ c) A B :=
    funext fun j => funext fun k => (complementary_view c p A B sa sb j k).symm
  have hn : evaluateRows B (fun _ => 1) = fun _ => 1 := by
    funext i
    simpa [evaluateRows] using hb.1 i
  have eq (v : ι → ℝ) : contrastSystem c (joint p A B) v ↔
      evaluateRows B v = fun i => p i / p (c i) := by
    rw [contrastSystem,he,joint_rows,joint_rows,hn]
    constructor
    · intro h
      have hx := flow_injective ha.2.1 h
      funext i
      have hh := congrFun hx i
      dsimp only [Function.comp_apply] at hh
      rw [mul_one] at hh
      exact (eq_div_iff (hp (c i)).ne').mpr ((mul_comm _ _).trans hh)
    · intro h
      rw [h]
      congr 1
      funext i
      dsimp only [Function.comp_apply]
      rw [mul_one,mul_div_cancel₀ _ (hp (c i)).ne']
  obtain ⟨hi,hs⟩ := evaluate_bijective hb.2.1
  constructor
  · obtain ⟨v,hv⟩ := hs (fun i => p i / p (c i))
    exact ⟨v,(eq v).mpr hv,fun w h => hi (((eq w).mp h).trans hv.symm)⟩
  · intro v hv
    rw [observedScore,joint_rows,(eq v).mp hv,flow_total ha.1]
    simp [intensity,pow_two,mul_div_assoc]

variable {X : Type*} [Nonempty X]

/-- `thm:observable` The observable score is maximal precisely for pairs separated at the root. -/
theorem score_maximum (c : Equiv.Perm ι) (T : Process X ι) (hT : Admissible c T)
    (x y : X) (hxy : x ≠ y) :
    (∃! v, contrastSystem c (pairLaw T x y) v) ∧
    ∀ v, contrastSystem c (pairLaw T x y) v →
      observedScore (pairLaw T x y) v ≤ intensity c T.prior ∧
      (observedScore (pairLaw T x y) v = intensity c T.prior ↔
        T.shape.common x y = Set.univ) := by
  obtain ⟨ha,sa⟩ := hT.valid_first x y
  obtain ⟨hb,sb⟩ := hT.valid_last x y
  obtain ⟨hex,hval⟩ := solve_contrast c _ _ _ (hT.positive _ ⟨x,y,rfl⟩) ha hb sa sb
  refine ⟨hex,?_⟩
  intro v hv
  have he : observedScore (pairLaw T x y) v =
      intensity c (marginal T (T.shape.common x y)) := hval v hv
  rw [he]
  by_cases ht : T.shape.common x y = Set.univ
  · simp [ht,hT.marginal_top]
  · have hl := hT.decreases x y hxy ht
    exact ⟨hl.le,iff_of_false hl.ne ht⟩

end StrandFibres
