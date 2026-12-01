module
public import KruskalLength.Compression
import Mathlib.Tactic.Abel

public section
namespace KruskalLength
open Module Submodule

variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

private def probe (x : Dual K V) (y : J → K) : (ArrayInput K V J → K) →ₗ[K] K where
  toFun f := f (x,y) - f (x,0) - f (0,y) + f (0,0)
  map_add' f g := by simp only [Pi.add_apply]; abel
  map_smul' c f := by simp [mul_add, mul_sub]

private theorem zero_gates_iff (X : J → O → V) :
    arrayRealizable (K := K) X 0 ↔ ∀ j o, X j o = 0 := by
  classical
  constructor
  · rintro ⟨R,hR,ho⟩ j o
    cases hR
    apply (Module.Free.chooseBasis K V).eval_injective
    ext x
    let y : J → K := Pi.single j 1
    have hi : arrayInitial (K := K) (V := V) J ≤ (probe x y).ker := by
      rw [arrayInitial, Submodule.span_le]
      rintro _ ((⟨a,rfl⟩ | ⟨k,rfl⟩) | h)
      · simp [LinearMap.mem_ker, probe]
      · simp [LinearMap.mem_ker, probe]
      · obtain rfl := Set.mem_singleton_iff.mp h
        simp [LinearMap.mem_ker, probe]
    have h := hi (ho o)
    change probe x y (arrayValue X o) = 0 at h
    simpa [probe, arrayValue, y, Pi.single_apply] using h
  · intro hz
    refine ⟨_, .start, fun o => ?_⟩
    have : arrayValue (K := K) X o = 0 := by ext p; simp [arrayValue, hz]
    rw [this]
    exact zero_mem _

/-- A compression can remove every active multiplication precisely when its kernel
has room for all the coefficient vectors. -/
theorem compress_to_zero_iff [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    0 ∈ compressedArrayBudgets (K := K) X W ↔
      finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W := by
  let S := coefficients (K := K) X
  have null_iff (T : V →ₗ[K] W) :
      S.map T = ⊥ ↔ ∀ j o, T (X j o) = 0 := by
    dsimp only [S]
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, coefficients, Submodule.span_le]
    constructor
    · intro h j o; exact h ⟨(j,o),rfl⟩
    · rintro h _ ⟨⟨j,o⟩,rfl⟩; exact h j o
  have hz : 0 ∈ compressedArrayBudgets (K := K) X W ↔ 0 ∈ compressedLengths S W := by
    constructor
    · rintro ⟨T,hT,h⟩
      have he := (null_iff T).mpr ((zero_gates_iff _).mp h)
      refine ⟨T,hT,?_⟩
      rw [he]
      simpa only [finrank_bot] using length_eq_dimension (⊥ : Submodule K W)
    · rintro ⟨T,hT,h⟩
      have hd := h.unique (length_eq_dimension (S.map T))
      have he := Submodule.finrank_eq_zero.mp hd.symm
      exact ⟨T,hT,(zero_gates_iff _).mpr ((null_iff T).mp he)⟩
  rw [hz, compression_spectrum S W hM]
  change _ ≤ 0 ∧ 0 ≤ _ ↔ _
  simp [S, Nat.sub_eq_zero_iff_le]

theorem conjecture_in_annihilable_range [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V)
    (hr : finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W)
    (L : ℕ) :
    (∃ m ∈ compressedArrayBudgets (K := K) X W, m + (finrank K V - finrank K W) ≤ L) ↔
      finrank K V - finrank K W ≤ L := by
  constructor
  · rintro ⟨m, _, h⟩; omega
  · intro h
    exact ⟨0, (compress_to_zero_iff X W hM).mpr hr, by simpa using h⟩

end KruskalLength
