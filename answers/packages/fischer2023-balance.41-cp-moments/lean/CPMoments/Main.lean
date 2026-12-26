module
public import CPMoments.TreeOrder
@[expose] public noncomputable section

namespace CPMoments
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem star_on (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ) (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ (allTrees i).filter (fun t => P t.rank),
        ∑ b ∈ (allTrees j).filter (fun t => Q t.rank),
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k := by
  classical
  let A := (allTrees i).filter (fun t => P t.rank)
  let B := (allTrees j).filter (fun t => Q t.rank)
  have ha (d : ℕ) : on M i P f d = ∑ a ∈ A, (a.weight M : ℝ)*(f a.rank : ℝ)^d := by
    simp [on, A, Finset.sum_filter]
  have hb (d : ℕ) : on M j Q g d = ∑ b ∈ B, (b.weight M : ℝ)*(g b.rank : ℝ)^d := by
    simp [on, B, Finset.sum_filter]
  simp only [star, ha, hb]
  trans ∑ d ∈ Finset.range (k+1), ∑ a ∈ A, ∑ b ∈ B,
    ((k.choose d : ℝ)*((a.weight M : ℝ)*(f a.rank : ℝ)^d))*
      ((b.weight M : ℝ)*(g b.rank : ℝ)^(k-d))
  · apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum (s := A), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc
    _ = (a.weight M : ℝ)*b.weight M *
        ∑ d ∈ Finset.range (k+1), (f a.rank : ℝ)^d * (g b.rank : ℝ)^(k-d) * k.choose d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    _ = _ := by rw [← add_pow]

theorem star_on_as_pairs (M : Model) (i j : ℕ) (P Q : ℕ → Prop) (f g : ℕ → ℕ)
    (k : ℕ) :
    star (on M i P f) (on M j Q g) k =
      ∑ a ∈ allTrees i, ∑ b ∈ allTrees j,
        if P a.rank ∧ Q b.rank then
          (a.weight M : ℝ) * b.weight M * ((f a.rank : ℝ) + g b.rank)^k
        else 0 := by
  classical
  rw [star_on, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a.rank <;> simp [h, Finset.sum_filter]

theorem rank_mem_cuts {D n : ℕ} (hn : 1 ≤ n) (hD : n ≤ D)
    {t : Tree} (ht : t ∈ allTrees n) : t.rank ∈ cuts D :=
  Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_Icc.mpr ⟨hn, hD⟩, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩

theorem openGap (M : Model) (D i j lo hi k : ℕ) (hi0 : 1 ≤ i) (hj0 : 1 ≤ j)
    (hsmall : min i j ≤ D) (hgap : ∀ a ∈ cuts D, ¬ (lo < a ∧ a < hi)) :
    joint M i j (fun a b => lo < max a b ∧ max a b < hi) k =
      star (on M i (fun r => lo < r ∧ r < hi) h) (on M j (· ≤ lo) id) k +
      star (on M j (fun r => lo < r ∧ r < hi) h) (on M i (· ≤ lo) id) k := by
  classical
  rw [star_on_as_pairs, star_on_as_pairs, Finset.sum_comm (s := allTrees j)]
  simp only [← Finset.sum_add_distrib]
  unfold joint
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hsplit : ¬ (lo < a.rank ∧ a.rank < hi) ∨ ¬ (lo < b.rank ∧ b.rank < hi) := by
    rcases min_le_iff.mp hsmall with hA | hB
    · exact Or.inl (hgap _ (rank_mem_cuts hi0 hA ha))
    · exact Or.inr (hgap _ (rank_mem_cuts hj0 hB hb))
  by_cases he : lo < max a.rank b.rank ∧ max a.rank b.rank < hi
  · by_cases hab : a.rank ≤ b.rank
    · have hmax := max_eq_right hab
      have hmin := min_eq_left hab
      have hbGap : lo < b.rank ∧ b.rank < hi := by simpa only [hmax] using he
      have haLo : a.rank ≤ lo := by
        rcases hsplit with hA | hB
        · omega
        · exact (hB hbGap).elim
      have yes : (lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo := ⟨hbGap,haLo⟩
      have no : ¬ ((lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo) := by omega
      rw [if_pos he, if_pos yes, if_neg no]
      simp only [combine, hmax, hmin, Nat.cast_add, id, zero_add]
      ring
    · have hab' := le_of_not_ge hab
      have hmax := max_eq_left hab'
      have hmin := min_eq_right hab'
      have haGap : lo < a.rank ∧ a.rank < hi := by simpa only [hmax] using he
      have hbLo : b.rank ≤ lo := by
        rcases hsplit with hA | hB
        · exact (hA haGap).elim
        · omega
      have yes : (lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo := ⟨haGap,hbLo⟩
      have no : ¬ ((lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo) := by omega
      rw [if_pos he, if_pos yes, if_neg no]
      simp only [combine, hmax, hmin, Nat.cast_add, id, add_zero]
  · have ha : ¬ ((lo < a.rank ∧ a.rank < hi) ∧ b.rank ≤ lo) := by omega
    have hb : ¬ ((lo < b.rank ∧ b.rank < hi) ∧ a.rank ≤ lo) := by omega
    rw [if_neg he, if_neg ha, if_neg hb, add_zero]

theorem star_scale_add (u v w : Moments) (p q : ℝ) (k : ℕ) :
    star u (fun d => p*v d+q*w d) k = p*star u v k + q*star u w k := by
  unfold star
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem star_fixed (M : Model) (n c k : ℕ) (P : ℕ → Prop) :
    star (power c) (on M n P id) k =
      ∑ t ∈ allTrees n, if P t.rank then (t.weight M : ℝ) * ((c : ℝ) + t.rank)^k else 0 := by
  have hleaf : allTrees 1 = {Tree.leaf} := by rw [allTrees]
  have hone : on M 1 (fun _ => True) (fun _ => c) = power c := by
    funext d
    simp [on, hleaf, power, Tree.weight]
  rw [← hone, star_on_as_pairs]
  simp [hleaf, Tree.weight]

private theorem power_zero_weight (M : Model) (n x : ℕ) :
    on M n (· = x) id 0 = ∑ t ∈ allTrees n, if t.rank = x then (t.weight M : ℝ) else 0 := by
  simp [on]

private theorem point_contribution (M : Model) (i j x k : ℕ) (P : ℕ → Prop) :
    on M i (· = x) id 0 * star (power (h x)) (on M j P id) k =
      ∑ a ∈ allTrees i, ∑ c ∈ allTrees j, if a.rank=x ∧ P c.rank then
        (a.weight M : ℝ)*c.weight M*((h x : ℝ)+c.rank)^k else 0 := by
  rw [star_fixed, power_zero_weight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases ha : a.rank=x <;> by_cases hc : P c.rank <;> simp [ha,hc] <;> ring

private theorem diagonal_contribution (M : Model) (i j x k : ℕ) :
    on M i (· = x) id 0 * on M j (· = x) id 0 * power (h x+x) k =
      ∑ a ∈ allTrees i, ∑ c ∈ allTrees j, if a.rank=x ∧ c.rank=x then
        (a.weight M : ℝ)*c.weight M*((h x : ℝ)+x)^k else 0 := by
  rw [power_zero_weight, power_zero_weight, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases ha : a.rank=x <;> by_cases hc : c.rank=x <;> simp [ha,hc,power]

private theorem boundary_pair (a c x b k : ℕ) (W : ℝ) (hb : b ≤ x) :
    (if max a c=x ∧ min a c≤b then W*(combine a c : ℝ)^k else 0) =
      (if a=x ∧ c≤b then W*((h x : ℝ)+c)^k else 0) +
      (if c=x ∧ a≤b then W*((h x : ℝ)+a)^k else 0) -
      (if b=x ∧ a=x ∧ c=x then W*((h x : ℝ)+x)^k else 0) := by
  by_cases ha : a=x
  · subst a
    by_cases hc : c=x
    · subst c
      by_cases ht : b=x
      · subst b
        simp [combine]
      · have hlt : ¬ x ≤ b := by omega
        simp [ht,hlt]
    · by_cases hcB : c≤b
      · simp [combine,max_eq_left (hcB.trans hb),min_eq_right (hcB.trans hb),hc,hcB]
      · rcases le_total x c with hxc | hcx
        · simp [max_eq_right hxc,hc,hcB]
        · simp [max_eq_left hcx,min_eq_right hcx,hc,hcB]
  · by_cases hc : c=x
    · subst c
      by_cases haB : a≤b
      · simp [combine,max_eq_right (haB.trans hb),min_eq_left (haB.trans hb),ha,haB]
      · rcases le_total a x with hax | hxa
        · simp [max_eq_right hax,min_eq_left hax,ha,haB]
        · simp [max_eq_left hxa,ha,haB]
    · rcases le_total a c with h | h
      · simp [max_eq_right h,ha,hc]
      · simp [max_eq_left h,ha,hc]

theorem pointBoundary (M : Model) (i j x b k : ℕ) (hb : b ≤ x) :
    joint M i j (fun a c => max a c=x ∧ min a c≤b) k = boundary M i j x b k := by
  dsimp only [boundary]
  rw [star_scale_add, point_contribution, point_contribution, diagonal_contribution,
    Finset.sum_comm (s := allTrees j)]
  by_cases hx : b=x
  · simp only [hx, true_and, if_true] at *
    simp only [joint, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun c _ =>
      by simpa [mul_comm,mul_left_comm,mul_assoc] using boundary_pair a.rank c.rank x x k ((a.weight M : ℝ)*c.weight M) le_rfl
  · simp only [if_neg hx, sub_zero, ← Finset.sum_add_distrib]
    unfold joint
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun c _ =>
      by simpa [hx,mul_comm,mul_left_comm,mul_assoc] using boundary_pair a.rank c.rank x b k ((a.weight M : ℝ)*c.weight M) hb

theorem finiteMoments (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    raw M n 1 = on M n (fun _ => True) id 1 / total M n ∧
      variance M n = on M n (fun _ => True) id 2 / total M n -
        (on M n (fun _ => True) id 1 / total M n)^2 := by
  simp [raw, variance, average, on]

theorem parentCut (M : Model) (n x b k : ℕ) (hn : 2 ≤ n) (hx : 1 ≤ b ∧ b ≤ x) :
    on M n (· ≤ h x + b) id k =
      ∑ i ∈ Finset.Ico 1 n, (branchWeight M n i : ℝ) *
        (joint M i (n-i) (fun a c => max a c < x) k + boundary M i (n-i) x b k) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  unfold on
  rw [sum_forks, Finset.sum_Ico_eq_sum_range]
  have hm : m+2-1 = m+1 := by omega
  rw [hm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hs : m+2-(1+i.val)=m+1-i.val := by omega
  rw [hs, Nat.add_comm 1 i.val, ← pointBoundary _ _ _ _ _ _ hx.2]
  unfold joint
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  have hsize : a.size+c.size = m+2 := by
    rw [size_of_mem ha,size_of_mem hc]
    omega
  rw [size_of_mem ha] at hsize
  simp only [Tree.rank, Tree.weight, size_of_mem ha, hsize, Nat.cast_mul, id]
  have he := combine_parent_cut (x:=x) (b:=b) (rank_positive a) (rank_positive c) hx.2
  by_cases hlt : max a.rank c.rank < x
  · have hne : max a.rank c.rank ≠ x := ne_of_lt hlt
    simp [he,hlt,hne,mul_assoc]
  · by_cases hEq : max a.rank c.rank=x ∧ min a.rank c.rank≤b
    · simp [he,hlt,hEq,mul_assoc]
    · simp only [he,hlt,hEq,false_or,if_false,add_zero,mul_zero]

end CPMoments
