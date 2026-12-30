module
public import WindowPooling.Packing

@[expose] public section
namespace WindowPoolingProof
open WindowPooling Finset

lemma clean_fraction (L : ℕ) :
    cleanWin L = (packedWins L 0 0 0 1 2 0:ℚ) / (6*128^L) := by
  have h := packed_fraction L 0 0 0 1 2 0 (by decide) (by decide) (by decide)
  have hs (y : Fin 0 → Category) : sequenceMass 0 y = 1 := by simp [sequenceMass]
  have ht (y : Fin 0 → Category) (j : Vote) : tally y j = 0 := by simp [tally]
  simpa only [mixedWin,Fintype.sum_unique,hs,ht,add_zero,mul_one,cleanWin] using h

lemma third_fraction (L : ℕ) :
    thirdWin L = (packedWins L L 0 1 0 1 2:ℚ) / (6*128^(L+L)) := by
  exact packed_fraction L L 0 1 0 1 2 (by decide) (by decide) (by decide)

lemma pooling_fraction (L : ℕ) : poolSlope L =
    (packedWins (2*L) 0 0 0 1 2 0:ℚ)/(6*128^(2*L)) -
    (packedWins L L 0 1 0 1 2:ℚ)/(6*128^(L+L)) := by
  rw [poolSlope,gamma,clean_fraction,third_fraction]
  ring

lemma clean_response (L : ℕ) :
    gamma L = (3*((packedWins L 0 0 0 1 2 0:ℚ)/(6*128^L))-1)/2 := by
  rw [gamma,clean_fraction]

lemma finite_comparisons (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    0 < gamma L ∧ 0 < poolSlope L ∧
    (poolSlope L ^ 2 > 2 * gamma L ^ 2 ↔ L ≤ 6) ∧
    (poolSlope L ^ 2 < 2 * gamma L ^ 2 ↔ 7 ≤ L) := by
  rw [pooling_fraction,clean_response]
  interval_cases L <;> decide +kernel

lemma single_site : poolSlope 1 = (2 - (35/128:ℚ)) * gamma 1 := by
  rw [pooling_fraction,clean_response]
  decide +kernel

end WindowPoolingProof
