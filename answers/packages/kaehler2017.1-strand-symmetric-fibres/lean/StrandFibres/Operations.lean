module

public import StrandFibres.Canopy

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

theorem serial_id (A : Table ι) : serial A (identityTable ι) = A := by
  funext i j
  simp [serial,flow,identityTable]

theorem id_serial (A : Table ι) : serial (identityTable ι) A = A :=
  funext fun i => flow_delta A i

/-- `lem:products` The identity is a symmetric regular channel. -/
theorem neutral (c : Equiv.Perm ι) :
    Regular (identityTable ι) ∧ SymmetricUnder c (identityTable ι) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    simp [identityTable]
  · intro v hv i
    simpa [identityTable] using hv i
  · intro i j
    unfold identityTable
    split <;> norm_num
  · intro i j
    simp [identityTable]

/-- `lem:products` Symmetric regular channels compose. -/
theorem channel_product (c : Equiv.Perm ι) (A B : Table ι)
    (ha : Regular A) (hb : Regular B) (sa : SymmetricUnder c A) (sb : SymmetricUnder c B) :
    Regular (serial A B) ∧ SymmetricUnder c (serial A B) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    exact (flow_total hb.1 (A i)).trans (ha.1 i)
  · intro v hv
    have h : ∀ j, flow v A j = 0 := by
      apply hb.2.1
      intro j
      rw [← hv j]
      simp only [flow,serial,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    exact ha.2.1 v h
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ha.2.2 i k) (hb.2.2 k j)
  · intro i j
    symm
    apply Fintype.sum_equiv c
    intro k
    rw [sa i k,sb k j]

end StrandFibres
