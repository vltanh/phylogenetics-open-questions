module

public import StrandFibres.ViewDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

theorem flow_injective {A : Table ι} (hA : RowIndependent A) :
    Function.Injective (fun v => flow v A) := by
  intro u v he
  have h : ∀ i, (u i - v i) = 0 := by
    apply hA (fun i => u i - v i)
    intro j
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun he j)
  exact funext fun i => sub_eq_zero.mp (h i)

theorem flow_onto {A : Table ι} (hA : RowIndependent A) :
    Function.Surjective (fun v => flow v A) := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v => flow v A
      map_add' := by intros; ext j; simp [flow,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext j; simp [flow,mul_assoc,Finset.mul_sum] }
  exact LinearMap.surjective_of_injective (f := f) (flow_injective hA)

theorem flow_total {A : Table ι} (hA : Normal A) (p : ι → ℝ) :
    ∑ j, flow p A j = ∑ i, p i := by
  unfold Normal at hA
  unfold flow
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hA,mul_one]

theorem flow_delta (A : Table ι) (i : ι) : flow (identityTable ι i) A = A i := by
  ext
  simp [flow,identityTable]

theorem flow_columns {A : Table ι} (hA : RowIndependent A) {u v : ι → ℝ}
    (h : ∀ i, ∑ j, A i j * u j = ∑ j, A i j * v j) : u = v := by
  funext i
  obtain ⟨a,ha⟩ := flow_onto hA (identityTable ι i)
  have eq (f : ι → ℝ) : ∑ r, a r * (∑ j, A r j * f j) = f i := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    change ∑ j, flow a A j * f j = _
    simp [ha,identityTable]
  rw [← eq u,← eq v]
  simp_rw [h]

/-- `lem:columns` Columns of an invertible channel separate hidden indices after positive rescaling. -/
theorem flow_separated {A : Table ι} (hA : RowIndependent A) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) : Separated p A := by
  intro i j hij
  obtain ⟨a,ha⟩ := flow_onto hA (identityTable ι i)
  have h : flow a A i * p j = flow a A j * p i := by
    simp only [flow,Finset.sum_mul,mul_assoc,hij]
  by_contra hne
  simp [ha,identityTable,hne,(hp j).ne'] at h

theorem factors {A D : Table ι} (hD : RowIndependent D) (hD' : Normal D)
    (hA : Normal A) : ∃ C : Table ι, A = serial C D ∧ Normal C := by
  choose C hC using fun i => flow_onto hD (A i)
  refine ⟨C,funext fun i => (hC i).symm,?_⟩
  intro i
  rw [← flow_total hD',show flow (C i) D = A i from hC i]
  exact hA i

end StrandFibres
