module
public import KruskalLength.Compression
public import Mathlib.LinearAlgebra.Matrix.Rank

public section
namespace KruskalLength
open Module Submodule

variable {K : Type*} [Field K] {I M O : ℕ}

/-- In coordinates the first-mode compression is ordinary left multiplication. -/
theorem matrix_spectrum (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    {n | ∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n} =
      Set.Icc (X.rank - (I-M)) (min X.rank M) := by
  let S := span K (Set.range X.col)
  have cols (T : Matrix (Fin M) (Fin I) K) :
      S.map T.mulVecLin = span K (Set.range (T * X).col) := by
    rw [show S = span K (Set.range X.col) from rfl, Submodule.map_span,
      ← Set.range_comp]
    rfl
  have eqSets : {n | ∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n} =
      compressedLengths S (Fin M → K) := by
    ext n
    constructor
    · rintro ⟨T,h,hk⟩
      refine ⟨T.mulVecLin, Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h), ?_⟩
      rwa [cols]
    · rintro ⟨f,hf,hk⟩
      let T := LinearMap.toMatrix' f
      have he : T.mulVecLin = f := LinearMap.ext fun v => f.toMatrix'_mulVec v
      refine ⟨T, ?_, ?_⟩
      · have hs : Function.Surjective T.mulVecLin := he ▸ hf
        simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp hs
      · rwa [← cols, he]
  rw [eqSets, compression_spectrum S _ (by simpa using hM)]
  simp [S, Matrix.finrank_span_range_col]

theorem length_bound_iff (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    (∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (I-M) ≤ X.rank) ↔ I-M ≤ X.rank := by
  constructor
  · rintro ⟨_,_,_,_,h⟩; omega
  · intro h
    have hXI : X.rank ≤ I := by simpa using (span K (Set.range X.col)).finrank_le
    have hs : X.rank - (I-M) ∈ Set.Icc (X.rank - (I-M)) (min X.rank M) :=
      ⟨le_rfl, le_min (by omega) (by omega)⟩
    rw [← matrix_spectrum X hM] at hs
    obtain ⟨T,hT,hk⟩ := hs
    exact ⟨T,hT,_,hk,by omega⟩

theorem three_identical_slabs (K : Type*) [Field K] :
    let X : Matrix (Fin 3) (Fin 1) K := fun _ _ => 1
    IsLeast {k | realizable (span K (Set.range X.col)) k} 1 ∧
    ¬ ∃ T : Matrix (Fin 1) (Fin 3) K, T.rank = 1 ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (3-1) ≤ 1 := by
  intro X
  have hc : Set.range X.col = {fun _ : Fin 3 => (1 : K)} := by
    change (Set.range (fun _ : Fin 1 => fun _ : Fin 3 => (1 : K))) = _
    exact Set.range_const
  have hn : (fun _ : Fin 3 => (1 : K)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  constructor
  · have e := length_eq_dimension (span K (Set.range X.col))
    rw [hc, finrank_span_singleton hn] at e
    rwa [hc]
  · rintro ⟨_,_,_,_,h⟩; omega

end KruskalLength
