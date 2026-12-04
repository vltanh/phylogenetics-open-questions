module

public import Furnas.Branching

@[expose] public noncomputable section
namespace Furnas
open scoped BigOperators

theorem singleton (M : Model) : m M 1 1 = 1 ∧ m M 1 2 = 1 := by
  simp [m, average, total, allTrees, Tree.rank, Tree.weight]

theorem zeroth_moment (M : Model) {n : ℕ} (hn : 0 < n) : m M n 0 = 1 := by
  simpa only [m, pow_zero] using average_const M n hn 1

theorem Tree.rank_pos (t : Tree) : 0 < t.rank := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    simp only [Tree.rank]
    split_ifs <;> omega

theorem Tree.rank_symm (l r : Tree) : (l.fork r).rank = (r.fork l).rank := by
  by_cases hl : l.size < r.size
  · have hR := not_lt_of_ge hl.le
    simp [Tree.rank, hl, hR, Nat.add_comm l.size r.size]
  · by_cases hr : r.size < l.size
    · simp [Tree.rank, hl, hr, Nat.add_comm l.size r.size]
    · have he : l.size = r.size := by omega
      simp [Tree.rank, he, min_comm, max_comm]

theorem W_pos {n : ℕ} (hn : 0 < n) : 0 < W n := by
  let t := caterpillar (n-1)
  have ht : t.size = n := by
    dsimp [t]
    rw [caterpillar_size]
    omega
  have h := t.mem_allTrees
  rw [ht] at h
  exact Finset.card_pos.mpr ⟨t.key,Finset.mem_image_of_mem Tree.key h⟩

/-- Furnas rank in a rectangular split block, expressed over the reals. -/
theorem rank_unequal_real (l r : Tree) (h : l.size < r.size) :
    ((l.fork r).rank : ℝ) = (offset (l.size + r.size) l.size : ℝ) - (W r.size : ℝ) +
      (W r.size : ℝ) * (l.rank : ℝ) + (r.rank : ℝ) := by
  simp only [Tree.rank, ite_eq_left h, Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub (show 1 ≤ l.rank from l.rank_pos)]
  push_cast
  ring

theorem fractional_unequal (l r : Tree) (h : l.size < r.size) :
    fractional (l.fork r) = (offset (l.size + r.size) l.size : ℝ) / W (l.size + r.size) +
      (W r.size : ℝ) / W (l.size + r.size) * ((l.rank : ℝ) - 1 + fractional r) := by
  have hj : (W r.size : ℝ) ≠ 0 := by exact_mod_cast (W_pos r.size_pos).ne'
  have hn : (W (l.size + r.size) : ℝ) ≠ 0 := by
    exact_mod_cast (W_pos (Nat.add_pos_left l.size_pos r.size)).ne'
  simp only [fractional, Tree.size, rank_unequal_real l r h]
  field_simp
  ring

theorem ordered_rank_moment (M : Model) (n k : ℕ) :
    m M (n+2) k = ∑ i ∈ Finset.Ico 1 (n+2),
      prob M (n+2) i * average M i (fun l => average M (n+2-i)
        (fun r => ((l.fork r).rank : ℝ)^k)) :=
  average_fork M n (fun t => (t.rank : ℝ)^k)

private theorem lin_average (M : Model) {n : ℕ} (hn : 0 < n) (c b : ℝ)
    (f : Tree → ℝ) :
    average M n (fun t => c + b * f t) = c + b * average M n f := by
  rw [average_add, average_const M n hn, average_mul]

private theorem quad_average (M : Model) {n : ℕ} (hn : 0 < n) (c b : ℝ)
    (f : Tree → ℝ) :
    average M n (fun t => (c + b * f t)^2) =
      c^2 + 2*c*b * average M n f + b^2 * average M n (fun t => (f t)^2) := by
  calc
    _ = average M n (fun t => c^2 + (2*c*b) * f t + b^2 * (f t)^2) := by
      apply average_congr M n
      intro t _
      ring
    _ = _ := by rw [average_add, lin_average M hn, average_mul]

theorem unequal_first_block (M : Model) (n i : ℕ) (hn : 0 < i) (hlt : i < n-i) :
    average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ))) =
      (offset n i : ℝ) - W (n-i) + (W (n-i) : ℝ) * m M i 1 + m M (n-i) 1 := by
  let j := n-i
  let c : ℝ := (offset n i : ℝ) - W j
  let w : ℝ := W j
  have hj : 0 < j := by dsimp [j]; omega
  have hi (l : Tree) (hl : l ∈ allTrees i) :
      average M j (fun r => ((l.fork r).rank : ℝ)) =
        c + w * (l.rank : ℝ) + m M j 1 := by
    have hL := size_of_mem_allTrees hl
    calc
      _ = average M j (fun r => c + w * (l.rank : ℝ) + (r.rank : ℝ)) := by
        apply average_congr M j
        intro r hr
        have hR := size_of_mem_allTrees hr
        rw [rank_unequal_real l r (by omega), hL,hR,
          show i+j=n from by dsimp [j]; omega]
      _ = _ := by simp only [m, pow_one, average_add, average_const M j hj]
  change average M i (fun l => average M j (fun r => ((l.fork r).rank : ℝ))) = c + w*m M i 1 + m M j 1
  rw [average_congr M i hi, average_add, average_const M i hn, lin_average M hn]
  simp only [m,pow_one]

theorem unequal_second_block (M : Model) (n i : ℕ) (hn : 0 < i) (hlt : i < n-i) :
    let j := n-i
    let c : ℝ := (offset n i : ℝ) - W j
    let w : ℝ := W j
    average M i (fun l => average M j (fun r => ((l.fork r).rank : ℝ)^2)) =
      c^2 + 2*c*w*m M i 1 + w^2*m M i 2 +
      2*(c+w*m M i 1)*m M j 1 + m M j 2 := by
  dsimp only
  let j := n-i
  let c : ℝ := (offset n i : ℝ) - W j
  let w : ℝ := W j
  have hj : 0 < j := by dsimp [j]; omega
  have hi (l : Tree) (hl : l ∈ allTrees i) :
      average M j (fun r => ((l.fork r).rank : ℝ)^2) =
        (c+w*(l.rank : ℝ))^2 + 2*(c+w*(l.rank : ℝ))*m M j 1 + m M j 2 := by
    have hL := size_of_mem_allTrees hl
    calc
      _ = average M j (fun r => (c+w*(l.rank : ℝ)+r.rank)^2) := by
        apply average_congr M j
        intro r hr
        have hR := size_of_mem_allTrees hr
        rw [rank_unequal_real l r (by omega), hL,hR,
          show i+j=n from by dsimp [j]; omega]
      _ = _ := by
        have h := quad_average M hj (c+w*(l.rank : ℝ)) 1 (fun r => (r.rank : ℝ))
        simpa only [one_mul,mul_one,m,pow_one,one_pow] using h
  change average M i (fun l => average M j (fun r => ((l.fork r).rank : ℝ)^2)) =
    c^2 + 2*c*w*m M i 1 + w^2*m M i 2 + 2*(c+w*m M i 1)*m M j 1 + m M j 2
  rw [average_congr M i hi, average_add, average_const M i hn, average_add, quad_average M hn]
  have hcross : average M i (fun l => 2*(c+w*(l.rank : ℝ))*m M j 1) =
      2*(c+w*m M i 1)*m M j 1 := by
    calc
      _ = average M i (fun l => (2*m M j 1)*(c+w*(l.rank : ℝ))) := by
        apply average_congr M i
        intro l _
        ring
      _ = _ := by
        rw [average_mul, lin_average M hn]
        unfold m
        simp only [pow_one]
        ring
  rw [hcross]
  simp only [m,pow_one]

private theorem average_swap (M : Model) (i j : ℕ) (f : Tree → Tree → ℝ) :
    average M i (fun l => average M j (f l)) =
      average M j (fun r => average M i (fun l => f l r)) := by
  simp_rw [average_as_mass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro l hl
  ring

private theorem sum_fold_sizes (n : ℕ) (hn : 2 ≤ n) (g : ℕ → ℝ)
    (hs : ∀ i ∈ Finset.Ico 1 n, g (n-i) = g i) :
    (∑ i ∈ Finset.Ico 1 n, g i) =
      ∑ i ∈ Finset.Icc 1 (n/2), (if 2*i=n then 1 else 2)*g i := by
  classical
  let low := Finset.Icc 1 (n/2)
  let high := Finset.Ico (n/2+1) n
  have hsplit : Finset.Ico 1 n = low ∪ high := by
    ext i
    simp only [low,high,Finset.mem_Ico,Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (Finset.mem_Icc.mp hi).2
    have hj' := (Finset.mem_Ico.mp hj).1
    omega
  have hflip : (∑ i ∈ high, g i) = ∑ i ∈ low.filter (fun i => 2*i ≠ n), g i := by
    apply Finset.sum_bij (fun i _ => n-i)
    · intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨ha,hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
    · intro i hi j hj he
      have hi' := (Finset.mem_Ico.mp hi).2
      have hj' := (Finset.mem_Ico.mp hj).2
      omega
    · intro i hi
      obtain ⟨hab, hne⟩ := Finset.mem_filter.mp hi
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hab
      exact ⟨n-i,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi
      exact (hs i (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
        (Finset.mem_Ico.mp hi).2⟩)).symm
  rw [hsplit, Finset.sum_union hd, hflip, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i+i=n <;> simp [two_mul,h]

/-- The exact split law and ordered-tree normalization give the daughter-rank
moment recurrence before expanding the polynomial in each block. -/
theorem split_rank_moment (M : Model) (n k : ℕ) (hn : 2 ≤ n) :
    m M n k = ∑ i ∈ Finset.Icc 1 (n/2),
      split M n i * average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k)) := by
  let g := fun i => prob M n i *
    average M i (fun l => average M (n-i) (fun r => ((l.fork r).rank : ℝ)^k))
  have hg (i : ℕ) (hi : i ∈ Finset.Ico 1 n) : g (n-i) = g i := by
    have hi' := (Finset.mem_Ico.mp hi).2
    have hstrip : n-(n-i)=i := by omega
    have hp : prob M n (n-i) = prob M n i := by
      cases M <;> simp [prob,hstrip,mul_comm]
    change prob M n (n-i) * _ = prob M n i * _
    rw [hp]
    congr 1
    rw [hstrip, average_swap]
    simp_rw [Tree.rank_symm]
  calc
    _ = ∑ i ∈ Finset.Ico 1 n, g i := by
      obtain ⟨r,rfl⟩ : ∃ r : ℕ, n=r+2 := ⟨n-2,by omega⟩
      exact ordered_rank_moment M r k
    _ = _ := by
      rw [sum_fold_sizes n hn g hg]
      apply Finset.sum_congr rfl
      intro i hi
      unfold split g
      ring

end Furnas
