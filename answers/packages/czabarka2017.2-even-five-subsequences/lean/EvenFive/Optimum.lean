import EvenFive.Growth
import EvenFive.Interchange

/-! Order of the profile minors follows from the relative first differences. The interchange step requires only smaller pattern sizes. -/
namespace EvenFive

theorem ordered_of_through {K : ℕ} (S : Through K) : Ordered K := by
  intro i j a b hi hij hj hab
  induction b,hab using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ b _ ih =>
    by_cases h : i=j
    · subst j; exact le_rfl
    by_cases e : b+1<j
    · rw [f_small e, f_small (show a<j by omega),mul_zero,zero_mul]
    have he := (spacing_of_through S (b+1)).mono hi hij hj (by omega)
    have hp := f_pos hi (show i≤b+1 by omega)
    have hq := f_pos (show 1 ≤ j by omega) (show j≤b+1 by omega)
    have eq := load_eq hi (show i≤b+1 by omega)
    have er := load_eq (show 1≤j by omega) (show j≤b+1 by omega)
    rw [Nat.add_sub_cancel] at eq er
    have hm : f j b * f i (b+1) ≤ f i b * f j (b+1) := by
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < ((b+1:ℕ):ℚ) by positivity)
      linarith only [congrArg (· * f j (b+1)) eq,congrArg (· * f i (b+1)) er,
        mul_le_mul_of_nonneg_right he (mul_pos hp hq).le]
    apply le_of_mul_le_mul_left _ (f_pos hi (show i≤b by omega))
    linarith only [mul_le_mul_of_nonneg_left hm (f_nn hi a),mul_le_mul_of_nonneg_right ih hp.le]

theorem through_all (K : ℕ) : Through K := by
  induction K with
  | zero => intro k hk hl; omega
  | succ K ih =>
    intro k hk hl
    by_cases hs : k ≤ 3
    · exact small_split hk hs
    have h : Through ((k+1)/2) := fun p hp hu => ih p hp (by omega)
    exact optimal_of_ordered (by omega) h (ordered_of_through h)

theorem split_maximum (k a b : ℕ) (hk : 1 ≤ k) :
    combine (profile a) (profile b) k ≤ f k (a+b) := through_all k k hk le_rfl a b

theorem pattern_growth (k n : ℕ) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    rate k n ≤ load (k+1) n - load k n :=
  spacing_of_through (through_all (k+1)) n k hk le_rfl hn

theorem copies_nonneg (t : RTree) (k : ℕ) : 0 ≤ copies t k := by
  induction t generalizing k with
  | leaf => simp [copies,singletonRow]; split <;> norm_num
  | node l r hl hr =>
    rw [copies,combine]
    apply add_nonneg (add_nonneg (hl k) (hr k))
    split
    · exact mul_nonneg (weight_pos _).le
        (add_nonneg (mul_nonneg (hl _) (hr _)) (mul_nonneg (hl _) (hr _)))
    · exact le_rfl

theorem copies_bound (t : RTree) (k : ℕ) (hk : 1 ≤ k) : copies t k ≤ f k (leaves t) := by
  induction t generalizing k with
  | leaf => simp [copies, leaves, f_leaf, singletonRow]
  | node l r hl hr =>
    rw [copies,leaves]
    apply le_trans _ (split_maximum k _ _ hk)
    unfold combine
    apply add_le_add (add_le_add (hl k hk) (hr k hk))
    split
    · next h =>
        have u (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :=
          mul_le_mul (hl i hi) (hr j hj) (copies_nonneg r j) (f_nn hi (leaves l))
        exact mul_le_mul_of_nonneg_left
          (add_le_add (u (k/2) ((k+1)/2) (by omega) (by omega))
            (u ((k+1)/2) (k/2) (by omega) (by omega))) (weight_pos k).le
    · exact le_rfl

theorem copies_even (e : RTree) (he : IsEven e) : copies e = profile (leaves e) := by
  induction e with
  | leaf => simp [copies,leaves,profile]
  | node l r hl hr =>
    obtain ⟨⟨ha,hb⟩,he,hf⟩ := he
    rw [copies,leaves,hl he,hr hf,profile_split _ _ ha hb]

theorem even_existence (n : ℕ) (hn : 1 ≤ n) : ∃ e : RTree, IsEven e ∧ leaves e = n := by
  revert hn
  refine induct_split (P:=fun n => 1 ≤ n → ∃ e : RTree, IsEven e ∧ leaves e=n)
    (by omega) (fun _ => ⟨.leaf,trivial,rfl⟩) ?_ n
  intro a b ha hab hb ia ib _
  obtain ⟨l,hl,el⟩ := ia ha
  obtain ⟨r,hr,er⟩ := ib (by omega)
  exact ⟨.node l r,⟨⟨by omega,by omega⟩,hl,hr⟩,by rw [leaves,el,er]⟩

theorem finite_even_all_patterns (k : ℕ) (e t : RTree) (hk : 1 ≤ k) (he : IsEven e)
    (hn : leaves t = leaves e) : copies t k ≤ copies e k := by
  rw [copies_even e he,←hn]
  exact copies_bound t k hk

end EvenFive
