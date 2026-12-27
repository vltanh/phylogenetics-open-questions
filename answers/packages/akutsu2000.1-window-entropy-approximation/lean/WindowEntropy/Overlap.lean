module
public import WindowEntropy.Tiles

/-! Intersections of translated tiles and their signed products. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
open scoped Classical

variable {n m k r d T : ℕ}

theorem both_interval (x y : Tile k m) (s t : ℕ) :
    both T x y s t = Ico (lo T x y s t) (hi T x y s t) := by
  ext j
  rw [both,mem_filter,mem_range,mem_Ico]
  unfold Covers lo hi
  omega

theorem both_le (x y : Tile k m) (s t : ℕ) : hi T x y s t - lo T x y s t ≤ T := by
  unfold lo hi; omega

theorem overlap_sum (p q : ℕ) (x y : Tile k m) (s t : ℕ) :
    overlap T p q x y s t =
    ∑ i ∈ range (hi T x y s t - lo T x y s t),
      signal p (s+lo T x y s t-beginAt T x+i) * signal q (t+lo T x y s t-beginAt T y+i) := by
  have e : overlap T p q x y s t = ∑ j ∈ both T x y s t,
      signal p (s+j-beginAt T x) * signal q (t+j-beginAt T y) := by
    rw [both,sum_filter,overlap]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : Covers T x (s+j) <;> by_cases b : Covers T y (t+j) <;> simp [patch,a,b]
  rw [e,both_interval,sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [show s+(lo T x y s t+i)-beginAt T x = s+lo T x y s t-beginAt T x+i by unfold lo; omega,
    show t+(lo T x y s t+i)-beginAt T y = t+lo T x y s t-beginAt T y+i by unfold lo; omega]

theorem overlap_cap (p q : ℕ) (x y : Tile k m) (s t : ℕ) :
    |overlap T p q x y s t| ≤ T := by
  rw [overlap_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [abs_mul] using (show ((hi T x y s t-lo T x y s t:ℕ):ℝ) ≤ T by
    exact_mod_cast both_le (T:=T) x y s t)

theorem overlap_small {ι : Type} {P : ι → ℕ} {δ : ℝ} (good : GoodCode P T δ)
    {i j : ι} (ne : i ≠ j) (x y : Tile k m) (s t : ℕ) :
    |overlap T (P i) (P j) x y s t| ≤ δ*T := by
  obtain ⟨_,_,hp,h⟩ := good
  obtain ⟨co,small,long⟩ := h i j ne
  rw [overlap_sum]
  exact short_correlation _ _ _ _ _ _ _ (hp i) (hp j) co (both_le ..) small long

theorem overlap_live {p q s t : ℕ} {x y : Tile k m} (h : overlap T p q x y s t ≠ 0) :
    ∃ j < m*T, Covers T x (s+j) ∧ Covers T y (t+j) := by
  by_contra! hn
  apply h
  refine sum_eq_zero fun j hj => ?_
  by_cases a : Covers T x (s+j)
  · simp [patch,hn j (mem_range.mp hj) a]
  simp [patch,a]

theorem letter_on (G : Game n m k d) (P : Key n m k r → ℕ) (i : Row n r)
    {u : ℕ} {x : Tile k m} (p : 0<T) (h : Covers T x u) :
    letter G P T i u = signal (P (key G i x)) (u-beginAt T x) := by
  unfold letter
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp [patch,h]
  intro y _ hn
  have ne : ¬Covers T y u := fun h' => hn (tile_unique p h' h)
  simp [patch,ne]

theorem letter_binary (G : Game n m k d) (P : Key n m k r → ℕ) (i : Row n r)
    {u : ℕ} (p : 0<T) (h : u < k*2*m*T) : |letter G P T i u| = 1 := by
  obtain ⟨x,hx⟩ := tile_exists p h
  rw [letter_on _ _ _ p hx,abs_signal]

theorem dot_tiles (G : Game n m k d) (P : Key n m k r → ℕ) (T : ℕ)
    (i j : Row n r) (s t : ℕ) :
    dot G P T i j s t =
      ∑ x, ∑ y, overlap T (P (key G i x)) (P (key G j y)) x y s t := by
  unfold dot letter overlap
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm
end WindowEntropy
