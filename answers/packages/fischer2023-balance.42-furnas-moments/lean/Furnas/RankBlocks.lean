module

public import Furnas.Finite

@[expose] public noncomputable section
namespace Furnas
open scoped BigOperators

private theorem average_rank_mass (M : Model) (n : ℕ) (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ t ∈ allTrees n, t.rank ∈ S) :
    average M n (fun t => f t.rank) = ∑ a ∈ S, p M n a * f a := by
  classical
  simp_rw [p, average_as_mass]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  trans ∑ a ∈ S, if t.rank = a then mass M n t * f a else 0
  · rw [Finset.sum_ite_eq, ite_eq_left (h t ht)]
  · apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> simp_all

private theorem symmetric_square (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    (∑ a ∈ S, ∑ b ∈ S, f a b) =
      ∑ a ∈ S, (f a a + 2*(∑ b ∈ S with a < b, f a b)) := by
  classical
  have hflip : (∑ a ∈ S, ∑ b ∈ S, if b < a then f a b else 0) =
      ∑ a ∈ S, ∑ b ∈ S, if a < b then f a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hf b a]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S,
        ((if a = b then f a b else 0) + (if a < b then f a b else 0) +
          (if b < a then f a b else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rcases lt_trichotomy a b with hl | rfl | hl
      · simp [hl,hl.ne,not_lt_of_ge hl.le]
      · simp
      · simp [hl,hl.ne.symm,not_lt_of_ge hl.le]
    _ = _ := by
      simp only [Finset.sum_add_distrib, hflip, Finset.sum_filter, two_mul]
      have he (a : ℕ) (ha : a ∈ S) :
          (∑ b ∈ S, if a = b then f a b else 0) = f a a := by
        rw [Finset.sum_ite_eq, ite_eq_left ha]
      rw [Finset.sum_congr rfl he]
      ring

/-- The equal-size rank is written as the rounded triangular offset plus the
larger rank. The range hypothesis suffices to remove natural subtraction. -/
theorem rank_equal_real (l r : Tree) (he : l.size = r.size) (hW : l.rank ≤ W l.size) :
    let a := min l.rank r.rank
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) +
      (↑(a-1) : ℝ) * W l.size - (a : ℝ) * (↑(a-1) : ℝ) / 2 + max (l.rank : ℝ) (r.rank : ℝ) := by
  let a := min l.rank r.rank
  have ha : 1 ≤ a := le_min l.rank_pos r.rank_pos
  have haW : a ≤ W l.size := (min_le_left _ _).trans hW
  have heven : Even (a*(a-1)) := by
    apply Nat.even_mul.mpr
    simp only [Nat.even_iff]
    omega
  have hdiv : (↑(a*(a-1)/2) : ℝ) = (a : ℝ) * (↑(a-1) : ℝ) / 2 := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mul_div_cancel' heven.two_dvd)
    push_cast at h
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    linarith
  have hsub : a*(a-1)/2 ≤ offset (l.size+r.size) l.size+(a-1)*W l.size := by
    calc
      _ ≤ a*(a-1) := Nat.div_le_self _ _
      _ ≤ W l.size*(a-1) := Nat.mul_le_mul_right _ haW
      _ ≤ _ := by rw [Nat.mul_comm]; omega
  change ((l.fork r).rank : ℝ) = _
  have hL : ¬l.size < r.size := by omega
  have hR : ¬r.size < l.size := by omega
  have h : (l.fork r).rank =
      offset (l.size+r.size) l.size+(a-1)*W l.size-a*(a-1)/2+max l.rank r.rank := by
    simp only [Tree.rank,ite_eq_right hL,ite_eq_right hR,a]
  rw [h, Nat.cast_add, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, hdiv]
  simp only [a, Nat.cast_max]

private theorem suffix_expansion (M : Model) (n a k : ℕ) (h : ℝ) :
    (∑ b ∈ Finset.Ioc a (W n), p M n b*(h+(b : ℝ))^k) =
      ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ)*h^(k-d)*pre M n a d := by
  simp_rw [add_comm h _, add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  unfold pre
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- In the triangular split block, the suffix formula gives the conditional
moment whenever the two equal-size daughter ranks lie in their rank range. -/
theorem equal_block_moment (M : Model) (i k : ℕ)
    (h : ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    average M i (fun l => average M i (fun r => ((l.fork r).rank : ℝ)^k)) = block M (2*i) i k := by
  classical
  let S := Finset.Icc 1 (W i)
  let shift := fun a : ℕ => (offset (2*i) i : ℝ) + (↑(a-1) : ℝ)*W i - (a : ℝ)*(↑(a-1) : ℝ)/2
  let f := fun a b : ℕ => (shift (min a b) + (max a b : ℕ))^k
  have hφ (l : Tree) (hl : l ∈ allTrees i) :
      average M i (fun r => ((l.fork r).rank : ℝ)^k) =
        average M i (fun r => f l.rank r.rank) := by
    apply average_congr M i
    intro r hr
    have hL := size_of_mem_allTrees hl
    have hR := size_of_mem_allTrees hr
    have hW := (Finset.mem_Icc.mp (h l hl)).2
    have he := rank_equal_real l r (hL.trans hR.symm) (by simpa only [hL] using hW)
    dsimp only at he
    rw [hL,hR,← two_mul] at he
    simp only [f,shift,he,Nat.cast_max]
  rw [average_congr M i hφ]
  have hMass (l : Tree) (_hl : l ∈ allTrees i) :
      average M i (fun r => f l.rank r.rank) = ∑ b ∈ S, p M i b * f l.rank b :=
    average_rank_mass M i S (f l.rank) h
  rw [average_congr M i hMass,
    average_rank_mass M i S (fun a => ∑ b ∈ S, p M i b * f a b) h]
  simp_rw [Finset.mul_sum]
  have hSym (a b : ℕ) :
      p M i a * (p M i b * f a b) = p M i b * (p M i a * f b a) := by
    dsimp [f]
    rw [min_comm b a,max_comm b a]
    ring
  rw [symmetric_square S _ hSym]
  unfold block
  rw [show 2*i-i=i by omega, ite_eq_right (Nat.lt_irrefl i)]
  apply Finset.sum_congr rfl
  intro a ha
  have hI : S.filter (fun b => a < b) = Finset.Ioc a (W i) := by
    have hapos := (Finset.mem_Icc.mp ha).1
    ext b
    simp only [S,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [hI]
  simp only [f, min_self, max_self]
  have hf : (∑ b ∈ Finset.Ioc a (W i), p M i a * (p M i b * (shift (min a b) + ↑(max a b))^k)) =
      p M i a * ∑ b ∈ Finset.Ioc a (W i), p M i b*(shift a+(b : ℝ))^k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hlt := (Finset.mem_Ioc.mp hb).1
    simp [min_eq_left hlt.le,max_eq_right hlt.le]
  rw [hf, suffix_expansion]
  dsimp [shift]
  ring

theorem unequal_block_moment (M : Model) (n i k : ℕ)
    (hi : 0 < i) (hlt : i < n-i) (hk : k = 1 ∨ k = 2) :
    average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) =
      block M n i k := by
  have hj : 0 < n-i := by omega
  rcases hk with rfl | rfl
  · simp only [pow_one]
    rw [unequal_first_block M n i hi hlt]
    unfold block
    rw [ite_eq_left hlt]
    norm_num [Finset.sum_range_succ, zeroth_moment M hi, zeroth_moment M hj]
    ring
  · rw [unequal_second_block M n i hi hlt]
    unfold block
    rw [ite_eq_left hlt]
    norm_num [Finset.sum_range_succ, zeroth_moment M hi, zeroth_moment M hj]
    ring

/-- The finite recurrence needs the published one-based rank bound only in
the equal-daughter block. All rank-weight and arithmetic steps are explicit. -/
theorem finite_moments_of_rank_support (M : Model) (n k : ℕ)
    (hn : 2 ≤ n) (hk : k = 1 ∨ k = 2)
    (support : ∀ i, 2*i = n → ∀ t ∈ allTrees i, t.rank ∈ Finset.Icc 1 (W i)) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i * block M n i k := by
  rw [split_rank_moment M n k hn]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
  by_cases hlt : i < n-i
  · exact unequal_block_moment M n i k (by omega) hlt hk
  · have he : 2*i = n := by omega
    have hs := support i he
    rw [← he, show 2*i-i=i by omega]
    exact equal_block_moment M i k hs

end Furnas
