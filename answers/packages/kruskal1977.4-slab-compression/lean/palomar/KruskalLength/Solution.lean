module
public import KruskalLength.Separated
public import KruskalLength.Matrices

public section

namespace KruskalLengthChallenge
open KruskalLength Module Submodule

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem length_eq_dimension [Module.Finite K V] (S : Submodule K V) :
    IsLeast {n | realizable S n} (finrank K S) :=
  KruskalLength.length_eq_dimension S

end

section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Module.Finite K V]

theorem compression_spectrum (S : Submodule K V) (W : Type*) [AddCommGroup W] [Module K W]
    [Module.Finite K W] (hM : finrank K W ≤ finrank K V) :
    compressedLengths S W = Set.Icc (finrank K S - (finrank K V - finrank K W))
      (min (finrank K S) (finrank K W)) :=
  KruskalLength.compression_spectrum S W hM

end

section
variable {K : Type*} [Field K] {I M O : ℕ}

theorem matrix_spectrum (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    {n | ∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n} =
      Set.Icc (X.rank - (I-M)) (min X.rank M) :=
  KruskalLength.matrix_spectrum X hM

theorem length_bound_iff (X : Matrix (Fin I) (Fin O) K) (hM : M ≤ I) :
    (∃ T : Matrix (Fin M) (Fin I) K, T.rank = M ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (I-M) ≤ X.rank) ↔ I-M ≤ X.rank :=
  KruskalLength.length_bound_iff X hM

theorem three_identical_slabs (K : Type*) [Field K] :
    let X : Matrix (Fin 3) (Fin 1) K := fun _ _ => 1
    IsLeast {k | realizable (span K (Set.range X.col)) k} 1 ∧
    ¬ ∃ T : Matrix (Fin 1) (Fin 3) K, T.rank = 1 ∧
      ∃ n, IsLeast {k | realizable (span K (Set.range (T * X).col)) k} n ∧
        n + (3-1) ≤ 1 :=
  KruskalLength.three_identical_slabs K

end

section
variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

theorem compress_to_zero_iff [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    0 ∈ compressedArrayBudgets (K := K) X W ↔
      finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W :=
  KruskalLength.compress_to_zero_iff X W hM

theorem conjecture_in_annihilable_range [Module.Finite K V] (X : J → O → V)
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V)
    (hr : finrank K (coefficients (K := K) X) ≤ finrank K V - finrank K W)
    (L : ℕ) :
    (∃ m ∈ compressedArrayBudgets (K := K) X W, m + (finrank K V - finrank K W) ≤ L) ↔
      finrank K V - finrank K W ≤ L :=
  KruskalLength.conjecture_in_annihilable_range X W hM hr L

end

section
variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

theorem separated_compression [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    ts.length - (finrank K V - finrank K W) ∈
      compressedArrayBudgets (K := K) (represented ts) W :=
  KruskalLength.separated_compression ts W hM

theorem optimal_separated_iff [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) {L : ℕ}
    (hL : IsLeast {n | arrayRealizable (K := K) (represented ts) n} L)
    (optimal : ts.length ≤ L) :
    (∃ m ∈ compressedArrayBudgets (K := K) (represented ts) W,
      m + (finrank K V - finrank K W) ≤ L) ↔ finrank K V - finrank K W ≤ L :=
  KruskalLength.optimal_separated_iff ts W hM hL optimal

end

end KruskalLengthChallenge
