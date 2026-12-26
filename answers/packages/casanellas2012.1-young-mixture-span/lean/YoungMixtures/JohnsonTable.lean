import YoungMixtures.JohnsonPairs
import YoungMixtures.JohnsonStates

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

def baseEdge (a b : Fin 6) (h : a ≠ b) : State (Fin 6) :=
  ⟨{a,b},Finset.card_pair h⟩

def baseRepresentative : Fin 16 → Fin 3 → State (Fin 6) :=
![
  ![baseEdge 0 1 (by decide), baseEdge 0 1 (by decide), baseEdge 0 1 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 1 (by decide), baseEdge 0 2 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 1 (by decide), baseEdge 2 3 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 0 1 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 0 2 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 0 3 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 1 2 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 1 3 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 2 3 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 3 4 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 0 1 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 0 2 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 0 4 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 2 3 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 2 4 (by decide)],
  ![baseEdge 0 1 (by decide), baseEdge 2 3 (by decide), baseEdge 4 5 (by decide)]]

@[simp] theorem representative_eq_inl (q : ℕ) (r : Fin 16) (i : Fin 3) :
    representative q r i = stateInl (baseRepresentative r i) := by
  fin_cases r <;> fin_cases i <;> apply Subtype.ext <;>
    simp [representative,baseRepresentative,edge,baseEdge,stateInl]

/-- The 27 ordered choices of pair orbitals. -/
def columns : Fin 27 → Fin 3 → Fin 3 :=
![
  ![0, 0, 0],
  ![0, 0, 1],
  ![0, 0, 2],
  ![0, 1, 0],
  ![0, 1, 1],
  ![0, 1, 2],
  ![0, 2, 0],
  ![0, 2, 1],
  ![0, 2, 2],
  ![1, 0, 0],
  ![1, 0, 1],
  ![1, 0, 2],
  ![1, 1, 0],
  ![1, 1, 1],
  ![1, 1, 2],
  ![1, 2, 0],
  ![1, 2, 1],
  ![1, 2, 2],
  ![2, 0, 0],
  ![2, 0, 1],
  ![2, 0, 2],
  ![2, 1, 0],
  ![2, 1, 1],
  ![2, 1, 2],
  ![2, 2, 0],
  ![2, 2, 1],
  ![2, 2, 2]]

theorem columns_bijective : Function.Bijective columns := by decide

def columnEquiv : Fin 27 ≃ (Fin 3 → Fin 3) :=
  Equiv.ofBijective columns columns_bijective

def orbital {α K : Type} [Fintype α] [Zero K] [One K]
    (r : Fin 3) (a b : State α) : K := if overlap a b = r then 1 else 0

theorem orbital_invariant {α K : Type} [Fintype α] [Zero K] [One K] (r : Fin 3) :
    MatrixInvariant group (orbital (α := α) (K := K) r) := by
  rintro g ⟨σ,rfl⟩ a b
  change orbital r (statePerm σ a) (statePerm σ b) = orbital r a b
  simp only [orbital, overlap_statePerm]

def starColumn {K : Type} [CommSemiring K] (q : ℕ) (t : Fin 27) :
    Tensor (JState q) (Fin 3) K :=
  fun x => ∑ h, ∏ i, orbital (columns t i) h (x i)

def internalCounts : Fin 16 → Fin 27 → ℕ :=
![
  ![6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  ![1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![1, 2, 0, 2, 1, 0, 0, 0, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![1, 2, 0, 2, 1, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  ![1, 2, 0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 0, 4, 0, 0, 1, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 2, 2, 0, 0, 1, 0, 2, 2, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 2, 2, 0, 1, 0, 0, 1, 2, 1, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 4, 0, 0, 0, 1, 4, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]

def mixedCounts : Fin 16 → Fin 27 → ℕ :=
![
  ![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 1, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def internalPairs : Fin 15 → State (Fin 6) :=
  ![baseEdge 0 1 (by decide), baseEdge 0 2 (by decide), baseEdge 0 3 (by decide),
    baseEdge 0 4 (by decide), baseEdge 0 5 (by decide), baseEdge 1 2 (by decide),
    baseEdge 1 3 (by decide), baseEdge 1 4 (by decide), baseEdge 1 5 (by decide),
    baseEdge 2 3 (by decide), baseEdge 2 4 (by decide), baseEdge 2 5 (by decide),
    baseEdge 3 4 (by decide), baseEdge 3 5 (by decide), baseEdge 4 5 (by decide)]

private def internalCodes : Fin 15 → ℕ :=
  ![3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48]

private theorem internalPairs_code (i : Fin 15) :
    (∑ a ∈ (internalPairs i).val, 2^a.val) = internalCodes i := by
  fin_cases i <;> norm_num [internalPairs, internalCodes, baseEdge,
    Finset.sum_insert, Finset.sum_singleton]

private theorem internalCodes_injective : Function.Injective internalCodes := by decide

private def internalPairEquiv : Fin 15 ≃ State (Fin 6) := by
  apply Equiv.ofBijective internalPairs
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    apply internalCodes_injective
    rw [← internalPairs_code i, ← internalPairs_code j, h]
  · norm_num [card_state, Nat.choose]

private def overlapCount (a b : State (Fin 6)) : ℕ :=
  ∑ i : Fin 6, if i ∈ a.val ∧ i ∈ b.val then 1 else 0

private theorem overlapCount_eq (a b : State (Fin 6)) :
    overlapCount a b = (overlap a b).val := by
  simp only [overlapCount, Finset.sum_boole, overlap, Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp

private theorem internalCounts_check :
    ∀ (r : Fin 16) (t : Fin 27),
      (∑ j : Fin 15, ∏ i : Fin 3,
        if overlapCount (internalPairs j) (baseRepresentative r i) = (columns t i).val
        then (1 : ℕ) else 0) = internalCounts r t := by decide +kernel

/-- These finite sums enumerate actual pairs among six ground symbols. -/
theorem internalCounts_exact (r : Fin 16) (t : Fin 27) :
    (∑ h : State (Fin 6), ∏ i, orbital (K := ℕ) (columns t i) h
      (baseRepresentative r i)) = internalCounts r t := by
  rw [← Equiv.sum_comp internalPairEquiv]
  change (∑ j : Fin 15, ∏ i, orbital (K := ℕ) (columns t i) (internalPairs j)
    (baseRepresentative r i)) = _
  simpa only [orbital, overlapCount_eq, Fin.ext_iff] using internalCounts_check r t

private theorem mixedCounts_check :
    ∀ (r : Fin 16) (t : Fin 27),
      (∑ a : Fin 6, ∏ i : Fin 3,
        if (if a ∈ (baseRepresentative r i).val then (1 : Fin 3) else 0) = columns t i
        then (1 : ℕ) else 0) = mixedCounts r t := by decide +kernel

theorem mixedCounts_exact (r : Fin 16) (t : Fin 27) :
    (∑ a : Fin 6, ∏ i : Fin 3,
      if (if a ∈ (baseRepresentative r i).val then (1 : Fin 3) else 0) = columns t i
      then (1 : ℕ) else 0) = mixedCounts r t :=
  mixedCounts_check r t

theorem outside_product {K : Type} [CommSemiring K] (t : Fin 27) :
    (∏ i : Fin 3, if (0 : Fin 3) = columns t i then (1 : K) else 0) =
      if t = 0 then 1 else 0 := by
  fin_cases t <;> norm_num [columns,Fin.prod_univ_succ]

/-- A direct bijective count of the whole hidden-state sum, valid for every q. -/
theorem starColumn_nat_representative (q : ℕ) (r : Fin 16) (t : Fin 27) :
    starColumn (K := ℕ) q t (representative q r) =
      internalCounts r t + q * mixedCounts r t +
        q.choose 2 * (if t = 0 then 1 else 0) := by
  unfold starColumn
  simp_rw [representative_eq_inl]
  rw [← (splitEquiv (α := Fin 6) (β := Fin q)).sum_comp]
  simp only [Fintype.sum_sum_type]
  change ((∑ h : State (Fin 6), ∏ i,
      orbital (columns t i) (stateInl h) (stateInl (baseRepresentative r i))) +
    ((∑ ab : Fin 6 × Fin q, ∏ i,
      orbital (columns t i) (cross ab.1 ab.2) (stateInl (baseRepresentative r i))) +
     (∑ h : State (Fin q), ∏ i,
      orbital (columns t i) (stateInr h) (stateInl (baseRepresentative r i))))) = _
  simp only [orbital,overlap_inl,overlap_cross_inl,overlap_inr_inl]
  have hin : (∑ h : State (Fin 6), ∏ i,
      if overlap h (baseRepresentative r i) = columns t i then (1 : ℕ) else 0) =
      internalCounts r t := internalCounts_exact r t
  rw [hin,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    outside_product,card_state]
  have hm : (∑ a : Fin 6, ∑ _b : Fin q, ∏ i : Fin 3,
      if (if a ∈ (baseRepresentative r i).val then (1 : Fin 3) else 0) = columns t i
      then (1 : ℕ) else 0) = q * mixedCounts r t := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, mixedCounts_exact]
    rfl
  change internalCounts r t + (_ + q.choose 2 * (if t = 0 then 1 else 0)) = _
  rw [← hm]
  rw [Nat.add_assoc]
  apply congrArg (fun n : ℕ => internalCounts r t + (n + q.choose 2 * (if t = 0 then 1 else 0)))
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : a ∈ (baseRepresentative r i).val <;> simp [h]

/-- The orbital star matrix is a quadratic polynomial in the number of extra symbols. -/
def table {K : Type} [Field K] (z : K) : Matrix (Fin 16) (Fin 27) K :=
  fun r t => (internalCounts r t : K) + z * (mixedCounts r t : K) +
    z * (z - 1) / 2 * (if t = 0 then 1 else 0)

theorem starColumn_cast {K : Type} [CommSemiring K] (q : ℕ) (t : Fin 27)
    (x : Fin 3 → JState q) :
    starColumn (K := K) q t x = (starColumn (K := ℕ) q t x : K) := by
  unfold starColumn orbital
  push_cast
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem starColumn_representative {K : Type} [Field K] [CharZero K]
    (q : ℕ) (r : Fin 16) (t : Fin 27) :
    starColumn (K := K) q t (representative q r) = table (q : K) r t := by
  rw [starColumn_cast,starColumn_nat_representative]
  push_cast
  simp only [cast_choose_two,table]

theorem weights_total {K : Type} [Ring K] : (∑ r, (weights r : K)) = 0 := by
  norm_num [weights,Fin.sum_univ_succ]

theorem table_annihilator {K : Type} [Field K] [CharZero K] (z : K) (t : Fin 27) :
    (∑ r, (weights r : K) * table z r t) = 0 := by
  fin_cases t <;>
    norm_num [weights,table,internalCounts,mixedCounts,Fin.sum_univ_succ] <;> ring

end YoungMixtures.Johnson
