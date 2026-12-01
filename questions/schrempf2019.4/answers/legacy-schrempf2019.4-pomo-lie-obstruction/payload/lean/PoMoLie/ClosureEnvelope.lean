import PoMoLie.MatrixTools
import Mathlib.Tactic.Abel

noncomputable section
open scoped BigOperators Matrix
namespace PoMoLie

theorem fixed_mem_reachable {K m : ℕ} (r : Fin (m + 1) → ℝ) (a : Fin K) :
    Pi.single (fixed a) 1 ∈ fixedReachable r := by
  apply Submodule.subset_span
  exact ⟨a, 0, by rw [pow_zero, Matrix.one_mulVec]⟩

theorem reachable_drift_mul {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (v : State K m → ℝ) (hv : v ∈ fixedReachable r) :
    drift r *ᵥ v ∈ fixedReachable r := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, j, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, j + 1, ?_⟩
    rw [Matrix.mulVec_mulVec, pow_succ']
  | zero => simpa using (fixedReachable r).zero_mem
  | add x y hx hy ihx ihy =>
    simpa only [Matrix.mulVec_add] using (fixedReachable r).add_mem ihx ihy
  | smul c x hx ih =>
    simpa only [Matrix.mulVec_smul] using (fixedReachable r).smul_mem c ih

theorem imagePart_mul_right {K m : ℕ} (W : Submodule ℝ (State K m → ℝ))
    (A B : Mat K m) (hA : A ∈ imagePart W) : A * B ∈ imagePart W := by
  intro j
  have hcol : (fun i => (A * B) i j) =
      ∑ k, (B k j) • (fun i => A i k) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [hcol]
  exact W.sum_mem (fun k _ => W.smul_mem _ (hA k))

theorem drift_mul_imagePart {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (A : Mat K m) (hA : A ∈ imagePart (fixedReachable r)) :
    drift r * A ∈ imagePart (fixedReachable r) := by
  intro j
  change drift r *ᵥ (fun i => A i j) ∈ fixedReachable r
  exact reachable_drift_mul r _ (hA j)

theorem mutation_mem_imagePart {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (μ : MutationRates K) : mutation μ ∈ imagePart (fixedReachable r) := by
  intro j
  have hcol : (fun i => mutation μ i j) =
      ∑ a : Fin K, (mutation μ (fixed a) j) • Pi.single (fixed a) 1 := by
    ext s
    cases s with
    | inl a => simp [Pi.single_apply]
    | inr z => simp [mutation, Pi.single_apply]
  rw [hcol]
  exact (fixedReachable r).sum_mem (fun a _ =>
    (fixedReachable r).smul_mem _ (fixed_mem_reachable r a))

theorem drift_mem_columnEnvelope {K m : ℕ} (r : Fin (m + 1) → ℝ) :
    drift r ∈ columnEnvelope (K := K) r :=
  (show Submodule.span ℝ {drift r} ≤ columnEnvelope r from le_sup_left)
    (Submodule.subset_span (by simp))

theorem generator_mem_columnEnvelope {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (d : ℝ) (μ : MutationRates K) : generator r d μ ∈ columnEnvelope r := by
  apply (columnEnvelope r).add_mem
  · exact (columnEnvelope r).smul_mem _ (drift_mem_columnEnvelope r)
  · exact (show imagePart (fixedReachable r) ≤ columnEnvelope r from le_sup_right)
      (mutation_mem_imagePart r μ)

/-- Every commutator in the envelope has image in the reachable column space. -/
theorem columnEnvelope_commutator_mem {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (A B : Mat K m) (hA : A ∈ columnEnvelope r) (hB : B ∈ columnEnvelope r) :
    commutator A B ∈ imagePart (fixedReachable r) := by
  rcases Submodule.mem_sup.mp hA with ⟨C, hC, U, hU, rfl⟩
  rcases Submodule.mem_span_singleton.mp hC with ⟨a, rfl⟩
  rcases Submodule.mem_sup.mp hB with ⟨E, hE, V, hV, rfl⟩
  rcases Submodule.mem_span_singleton.mp hE with ⟨b, rfl⟩
  have heq : commutator (a • drift r + U) (b • drift r + V) =
      (a • (drift r * V) + b • (U * drift r) + U * V) -
      (b • (drift r * U) + a • (V * drift r) + V * U) := by
    simp only [commutator, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul]
    rw [mul_comm b a]
    abel
  rw [heq]
  apply (imagePart (fixedReachable r)).sub_mem
  · apply (imagePart (fixedReachable r)).add_mem
    · apply (imagePart (fixedReachable r)).add_mem
      · exact (imagePart (fixedReachable r)).smul_mem _ (drift_mul_imagePart r V hV)
      · exact (imagePart (fixedReachable r)).smul_mem _
          (imagePart_mul_right _ U (drift r) hU)
    · exact imagePart_mul_right _ U V hU
  · apply (imagePart (fixedReachable r)).add_mem
    · apply (imagePart (fixedReachable r)).add_mem
      · exact (imagePart (fixedReachable r)).smul_mem _ (drift_mul_imagePart r U hU)
      · exact (imagePart (fixedReachable r)).smul_mem _
          (imagePart_mul_right _ V (drift r) hV)
    · exact imagePart_mul_right _ V U hV

theorem columnEnvelope_closed {K m : ℕ} (r : Fin (m + 1) → ℝ) :
    BracketClosed (columnEnvelope (K := K) r) := by
  intro A hA B hB
  exact (show imagePart (fixedReachable r) ≤ columnEnvelope r from le_sup_right)
    (columnEnvelope_commutator_mem r A B hA hB)

theorem generatedPoMo_le_columnEnvelope {K m : ℕ} (r : Fin (m + 1) → ℝ) :
    generatedPoMo (K := K) r ≤ columnEnvelope r :=
  sInf_le ⟨columnEnvelope_closed r, generator_mem_columnEnvelope r⟩


theorem generator_mem_generatedPoMo {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (d : ℝ) (μ : MutationRates K) : generator r d μ ∈ generatedPoMo r := by
  apply Submodule.mem_sInf.mpr
  intro L hL
  exact hL.2 d μ

theorem generatedPoMo_closed {K m : ℕ} (r : Fin (m + 1) → ℝ) :
    BracketClosed (generatedPoMo (K := K) r) := by
  intro A hA B hB
  apply Submodule.mem_sInf.mpr
  intro L hL
  exact hL.1 A (Submodule.mem_sInf.mp hA L hL)
    B (Submodule.mem_sInf.mp hB L hL)

theorem generatedPoMo_commutator_mem {K m : ℕ} (r : Fin (m + 1) → ℝ)
    (A B : Mat K m) (hA : A ∈ generatedPoMo r) (hB : B ∈ generatedPoMo r) :
    commutator A B ∈ imagePart (fixedReachable r) :=
  columnEnvelope_commutator_mem r A B (generatedPoMo_le_columnEnvelope r hA)
    (generatedPoMo_le_columnEnvelope r hB)

/-- Rank-one elementary controls separate an associative product from Lie brackets. -/
theorem rank_one_product_mem {K m : ℕ} (L : Submodule ℝ (Mat K m))
    (hc : BracketClosed L) (E A : Mat K m) (hE : E ∈ L) (hA : A ∈ L)
    (hEE : E * E = -E) (c : ℝ) (hEAE : E * A * E = c • E) : E * A ∈ L := by
  exact ClosureTools.right_mul_mem L hc E A hE hA hEE c hEAE

theorem rank_one_products_mem {K m : ℕ} (L : Submodule ℝ (Mat K m))
    (hc : BracketClosed L) (E A : Mat K m) (hE : E ∈ L) (hA : A ∈ L)
    (hEE : E * E = -E) (c : ℝ) (hEAE : E * A * E = c • E) :
    E * A ∈ L ∧ A * E ∈ L := by
  have hEA := rank_one_product_mem L hc E A hE hA hEE c hEAE
  refine ⟨hEA, ?_⟩
  have heq : A * E = E * A - commutator E A := by
    unfold commutator
    abel
  rw [heq]
  exact L.sub_mem hEA (hc E hE A hA)

end PoMoLie
