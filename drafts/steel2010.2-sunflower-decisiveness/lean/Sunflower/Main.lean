import Sunflower.Defs

namespace Sunflower
open scoped BigOperators

theorem block_card (e m b : ℕ) :
    Fintype.card (BlockHistory e m b) = blockWays e m b := by
  induction m generalizing b with
  | zero => by_cases h : b = 0 <;> simp [BlockHistory, blockWays, h]
  | succ m ih =>
      cases b with
      | zero =>
          have eq : BlockHistory e (m+1) 0 ≃ Empty := Equiv.refl _
          rw [Fintype.card_congr eq]
          simp [blockWays]
      | succ b =>
          have eq : BlockHistory e (m+1) (b+1) ≃
              ((BlockHistory e m (b+1) × Fin (2*m+b+1)) ⊕ (BlockHistory e m b × Fin (e-b))) := Equiv.refl _
          rw [Fintype.card_congr eq]
          simp [blockWays, Fintype.card_sum, Fintype.card_prod, ih, Nat.mul_comm]

theorem a_above (m b : ℕ) (h : m < b) : a m b = 0 := by
  induction m generalizing b with
  | zero => simp [a, Nat.ne_of_gt h]
  | succ m ih =>
      cases b with
      | zero => omega
      | succ b =>
          simp [a, ih (b + 1) (by omega), ih b (by omega)]

theorem block_closed (e m b : ℕ) :
    blockWays e m b = e.descFactorial b * a m b := by
  induction m generalizing b with
  | zero => by_cases h : b = 0 <;> simp [blockWays, a, h]
  | succ m ih =>
      cases b with
      | zero => simp [blockWays, a]
      | succ b =>
          simp only [blockWays, a, ih, Nat.descFactorial_succ]
          ring

theorem good_card (e : ℕ) (ms : List ℕ) :
    Fintype.card (GoodHistory e ms) = goodWays e ms := by
  induction ms generalizing e with
  | nil =>
      have eq : GoodHistory e [] ≃ Unit := Equiv.refl _
      rw [Fintype.card_congr eq]
      simp [goodWays]
  | cons m ms ih =>
      have eq : GoodHistory e (m::ms) ≃ (Σ b : Fin (m+1), BlockHistory e m b.val × GoodHistory (e-b.val) ms) := Equiv.refl _
      rw [Fintype.card_congr eq]
      simp [goodWays, Fintype.card_sigma, Fintype.card_prod, block_card, ih]

theorem falling_join (e b c : ℕ) :
    e.descFactorial b * (e - b).descFactorial c = e.descFactorial (b + c) := by
  simpa [Nat.add_sub_cancel_left, Nat.mul_comm] using
    (Nat.descFactorial_mul_descFactorial (n := e) (k := b) (m := b + c)
      (Nat.le_add_right b c))


/-- Reindex the recursive occupancy type through its literal product
without relying on definitional equality of Fintype instance proofs. -/
private theorem sum_occupancies_cons {A : Type*} [AddCommMonoid A] (m : Nat) (ms : List Nat)
    (f : Occupancies (m::ms) → A) :
    (∑ bs : Occupancies (m::ms),f bs)=∑ b : Fin (m+1),∑ bs : Occupancies ms,f (b,bs) := by
  let eq : Occupancies (m::ms) ≃ (Fin (m+1) × Occupancies ms) := Equiv.refl _
  calc
    _ = ∑ bs : Fin (m+1) × Occupancies ms,f bs := Fintype.sum_equiv eq _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

theorem count_formula (e : ℕ) (ms : List ℕ) : goodWays e ms = closedCount e ms := by
  induction ms generalizing e with
  | nil =>
      letI : Unique (Occupancies []) := inferInstanceAs (Unique Unit)
      simp [goodWays,closedCount,used,occupancyWeight]
  | cons m ms ih =>
      simp only [goodWays, block_closed, ih, closedCount, sum_occupancies_cons, used, occupancyWeight]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro bs hbs
      rw [show e.descFactorial b.val * a m b.val *
          ((e - b.val).descFactorial (used ms bs) * occupancyWeight ms bs) =
          (e.descFactorial b.val * (e - b.val).descFactorial (used ms bs)) *
          (a m b.val * occupancyWeight ms bs) by ring,
        falling_join]

theorem used_le (ms : List ℕ) (bs : Occupancies ms) : used ms bs ≤ ms.sum := by
  induction ms with
  | nil => simp [used]
  | cons m ms ih =>
      rcases bs with ⟨b, bs⟩
      simpa [used] using Nat.add_le_add (Nat.le_of_lt_succ b.isLt) (ih bs)

theorem excessive_occupancy_zero (e : ℕ) (ms : List ℕ) (bs : Occupancies ms)
    (h : e < used ms bs) :
    e.descFactorial (used ms bs) * occupancyWeight ms bs = 0 := by
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem full_card (e n : ℕ) : Fintype.card (FullHistory e n) = totalWays e n := by
  have eq : FullHistory e n ≃ ((s : Fin n) → Fin (e+2*s.val)) := Equiv.refl _
  rw [Fintype.card_congr eq,Fintype.card_pi]
  simp [totalWays]

theorem total_positive (e n : ℕ) (he : 0 < e) : 0 < totalWays e n := by
  unfold totalWays
  exact Finset.prod_pos fun s _ => by omega

theorem probability_formula (e : ℕ) (ms : List ℕ) :
    successProbability e ms = (closedCount e ms : ℚ) / (totalWays e ms.sum : ℚ) := by
  rw [successProbability, count_formula]

theorem coefficient_convolution (m : ℕ) (ms : List ℕ) (b : ℕ) :
    coefficient (m :: ms) b =
      ∑ j : Fin (m + 1), if j.val ≤ b then a m j.val * coefficient ms (b - j.val) else 0 := by
  classical
  simp only [coefficient, sum_occupancies_cons, used, occupancyWeight]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j.val ≤ b
  · simp only [if_pos h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro bs hbs
    have heq : j.val + used ms bs = b ↔ used ms bs = b - j.val := by omega
    by_cases he : used ms bs = b - j.val <;> simp [heq, he,Nat.add_sub_of_le h]
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro bs hbs
    have hn : j.val + used ms bs ≠ b := by omega
    simp [hn]

theorem count_by_coefficients (e : ℕ) (ms : List ℕ) :
    closedCount e ms =
      ∑ b : Fin (ms.sum + 1), e.descFactorial b.val * coefficient ms b.val := by
  classical
  unfold closedCount coefficient
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro bs hbs
  let b : Fin (ms.sum + 1) := ⟨used ms bs, Nat.lt_succ_of_le (used_le ms bs)⟩
  symm
  rw [Finset.sum_eq_single b]
  · simp [b]
  · intro j hj hjb
    have hne : used ms bs ≠ j.val := by
      intro h
      apply hjb
      apply Fin.ext
      simpa [b] using h.symm
    simp [hne]
  · simp

theorem zero_color (e : ℕ) (ms : List ℕ) : goodWays e (0 :: ms) = goodWays e ms := by
  simp [goodWays, blockWays]

theorem remove_zero_colors (e : ℕ) (ms : List ℕ) :
    goodWays e ms = goodWays e (removeZeros ms) := by
  induction ms generalizing e with
  | nil => rfl
  | cons m ms ih =>
      by_cases hm : m = 0
      · subst m
        simpa only [removeZeros, ite_true, zero_color] using ih e
      · simp only [removeZeros, if_neg hm, goodWays]
        apply Finset.sum_congr rfl
        intro b hb
        rw [ih]

theorem one_color_step (e : ℕ) (ms : List ℕ) :
    goodWays e (1 :: ms) = e * goodWays (e - 1) ms := by
  simp [goodWays, blockWays, Fin.sum_univ_two]

theorem singleton_petals (e r : ℕ) : goodWays e (List.replicate r 1) = e.descFactorial r := by
  induction r generalizing e with
  | zero => simp [goodWays]
  | succ r ih =>
      rw [List.replicate_succ, one_color_step, ih]
      cases e with
      | zero => simp [Nat.zero_descFactorial_succ]
      | succ e => simpa only [Nat.add_sub_cancel] using (Nat.succ_descFactorial_succ e r).symm

theorem positive_weight_uses_slots (ms : List ℕ) (bs : Occupancies ms)
    (hp : ∀ m ∈ ms, 0 < m) (hw : 0 < occupancyWeight ms bs) :
    ms.length ≤ used ms bs := by
  induction ms with
  | nil => simp [used]
  | cons m ms ih =>
      rcases bs with ⟨b, bs⟩
      have hm : 0 < m := hp m (by simp)
      have hparts : 0 < a m b.val ∧ 0 < occupancyWeight ms bs := by
        constructor
        · apply Nat.pos_of_ne_zero
          intro ha
          simpa [occupancyWeight,ha] using hw
        · apply Nat.pos_of_ne_zero
          intro hb
          simpa [occupancyWeight,hb] using hw
      have hb : 0 < b.val := by
        by_contra h
        have hb0 : b.val = 0 := by omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        simp [hb0, a] at hparts
      have hrest := ih bs (fun x hx => hp x (by simp [hx])) hparts.2
      simp only [List.length_cons, used]
      omega

theorem too_many_colors (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : e < ms.length) : goodWays e ms = 0 := by
  rw [count_formula]
  unfold closedCount
  apply Finset.sum_eq_zero
  intro bs hbs
  by_cases hw : occupancyWeight ms bs = 0
  · simp [hw]
  · apply excessive_occupancy_zero
    have hh := positive_weight_uses_slots ms bs hp (Nat.pos_of_ne_zero hw)
    omega


theorem a_one_positive (m : ℕ) (hm : 0 < m) : 0 < a m 1 := by
  cases m with
  | zero => omega
  | succ m =>
      induction m with
      | zero => norm_num [a]
      | succ m ih =>
          change 0 < (2 * (m + 1) + 0 + 1) * a (m + 1) 1 + a (m + 1) 0
          exact Nat.add_pos_left (Nat.mul_pos (by omega) (ih (by omega))) _

theorem good_positive (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) (h : ms.length ≤ e) : 0 < goodWays e ms := by
  induction ms generalizing e with
  | nil => simp [goodWays]
  | cons m ms ih =>
      have hm : 0 < m := hp m (by simp)
      have he : 0 < e := by simp only [List.length_cons] at h; omega
      have hr : ms.length ≤ e - 1 := by simp only [List.length_cons] at h; omega
      have hg : 0 < goodWays (e - 1) ms := ih (e - 1) (fun x hx => hp x (by simp [hx])) hr
      have hb : 0 < blockWays e m 1 := by
        rw [block_closed, Nat.descFactorial_one]
        exact Nat.mul_pos he (a_one_positive m hm)
      let j : Fin (m + 1) := ⟨1, by omega⟩
      have ht : 0 < blockWays e m j.val * goodWays (e - j.val) ms := Nat.mul_pos hb hg
      apply lt_of_lt_of_le ht
      change blockWays e m j.val*goodWays (e-j.val) ms ≤
        ∑ b : Fin (m+1),blockWays e m b.val*goodWays (e-b.val) ms
      exact Finset.single_le_sum (f := fun b : Fin (m+1) => blockWays e m b.val*goodWays (e-b.val) ms) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem capacity_iff (e : ℕ) (ms : List ℕ)
    (hp : ∀ m ∈ ms, 0 < m) : 0 < goodWays e ms ↔ ms.length ≤ e := by
  constructor
  · intro h
    by_contra hn
    have hz := too_many_colors e ms hp (by omega)
    omega
  · exact good_positive e ms hp

/-- Merge single-color observations using only the published binary merge
property. No multicolor uniqueness statement is a hypothesis. -/
theorem merge_singles {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t t' : Obj) (colors : Finset Color)
    (hempty : obs t ∅ = obs t' ∅)
    (hpair : colors.Pairwise fun i j => Disjoint (support i) (support j))
    (hmerge : ∀ A B : Finset Color,
      Disjoint (UnionSupport support A) (UnionSupport support B) →
      obs t A = obs t' A → obs t B = obs t' B →
      obs t (A ∪ B) = obs t' (A ∪ B))
    (hsingle : SameSingles obs colors t t') : obs t colors = obs t' colors := by
  revert hpair hsingle
  induction colors using Finset.induction_on with
  | empty => intro _ _; exact hempty
  | @insert i colors hi ih =>
      intro hpair hsingle
      have hrest : colors.Pairwise fun i j => Disjoint (support i) (support j) :=
        hpair.mono (Finset.subset_insert i colors)
      have hsrest : SameSingles obs colors t t' := fun j hj =>
        hsingle j (Finset.mem_insert_of_mem hj)
      have hd : Disjoint (UnionSupport support {i}) (UnionSupport support colors) := by
        simp only [UnionSupport, Finset.singleton_biUnion]
        apply Finset.disjoint_left.mpr
        intro e hei hec
        rcases Finset.mem_biUnion.mp hec with ⟨j, hj, hej⟩
        have hij : i ≠ j := by intro h; subst j; exact hi hj
        exact (Finset.disjoint_left.mp
          (hpair (Finset.mem_insert_self i colors) (Finset.mem_insert_of_mem hj) hij)) hei hej
      simpa using hmerge {i} colors hd
        (hsingle i (Finset.mem_insert_self i colors)) (ih hrest hsrest)

/-- Necessity from a genuine two-group ambiguity, preserving the entire
complementary union, rather than just one other singleton observation. -/
theorem overlap_prevents_uniqueness {Color Edge Obj Data : Type*}
    [DecidableEq Color] [DecidableEq Edge]
    (support : Color → Finset Edge) (obs : Obj → Finset Color → Data)
    (t : Obj) (colors : Finset Color)
    (restrict : ∀ t' A i, i ∈ A → obs t A = obs t' A → obs t {i} = obs t' {i})
    (ambiguous : ∀ i ∈ colors,
      ¬Disjoint (support i) (UnionSupport support (colors.erase i)) →
      ∃ t', t' ≠ t ∧ obs t {i} = obs t' {i} ∧
        obs t (colors.erase i) = obs t' (colors.erase i))
    (unique : ∀ t', SameSingles obs colors t t' → t' = t) :
    colors.Pairwise fun i j => Disjoint (support i) (support j) := by
  intro i hi j hj hij
  by_contra hd
  have hbig : ¬Disjoint (support i) (UnionSupport support (colors.erase i)) := by
    intro h
    apply hd
    apply Finset.disjoint_left.mpr
    intro e hei hej
    apply (Finset.disjoint_left.mp h) hei
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, hej⟩
  obtain ⟨t', hne, hsingle, hrest⟩ := ambiguous i hi hbig
  apply hne
  apply unique t'
  intro q hq
  by_cases hqi : q = i
  · simpa [hqi] using hsingle
  · exact restrict t' (colors.erase i) q (Finset.mem_erase.mpr ⟨hqi, hq⟩) hrest

/-- Additional observations can only increase identification probability. -/
theorem observation_monotonicity {Obj Data : Type*} {I J : Type*}
    (small : Obj → I → Data) (large : Obj → J → Data) (t : Obj)
    (determines : ∀ t', (∀ j, large t j = large t' j) → ∀ i, small t i = small t' i)
    (unique : ∀ t', (∀ i, small t i = small t' i) → t' = t) :
    ∀ t', (∀ j, large t j = large t' j) → t' = t := by
  intro t' h
  exact unique t' (determines t' h)

end Sunflower
