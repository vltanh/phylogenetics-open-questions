module

public import I2Min.Shapes

public noncomputable section

namespace I2Min

theorem toll_eq_zero {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    toll i j = 0 ↔ i = j := by
  by_cases hz : i+j-2=0
  · have he : i=j := by omega
    simp [toll, he]
  · have hz' : ((i+j-2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
    rw [toll, div_eq_zero_iff]
    simp only [Nat.cast_eq_zero, hz', or_false]
    rcases le_total i j with h | h
    · rw [max_eq_right h, min_eq_left h]
      omega
    · rw [max_eq_left h, min_eq_right h]
      omega

theorem toll_pos_of_ne {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : i ≠ j) :
    0 < toll i j :=
  lt_of_le_of_ne (toll_nonneg i j) (Ne.symm (fun hz => h ((toll_eq_zero hi hj).1 hz)))

theorem toll_leaf (j : ℕ) (hj : 2 ≤ j) : toll 1 j = 1 := by
  rw [toll, max_eq_right (show 1 ≤ j by omega), min_eq_left (show 1 ≤ j by omega),
    show 1+j-2=j-1 by omega]
  exact div_self (by exact_mod_cast (show j-1 ≠ 0 by omega))

theorem size_perfect (k : ℕ) : (perfect k).size = 2^k := by
  induction k with
  | zero => rfl
  | succ k hk => simp [perfect, Tree.size, hk, pow_succ, Nat.mul_two]

theorem raw_perfect (k : ℕ) : (perfect k).raw = 0 := by
  induction k with
  | zero => rfl
  | succ k hk => simp [perfect, Tree.raw, hk, toll]

theorem perfect_of_raw_eq_zero (t : Tree) (h : t.raw = 0) : ∃ k, t = perfect k := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | fork l r hl hr =>
    have hl0 := l.raw_nonneg
    have hr0 := r.raw_nonneg
    have ht := toll_nonneg l.size r.size
    simp only [Tree.raw] at h
    have hsame := (toll_eq_zero l.size_pos r.size_pos).mp (by linarith)
    obtain ⟨i, hi⟩ := hl (by linarith)
    obtain ⟨j, hj⟩ := hr (by linarith)
    rw [hi,hj,size_perfect,size_perfect] at hsame
    have he : i=j := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hsame
    exact ⟨i+1, by simp [perfect, hi, hj, he]⟩

private theorem odd_child (l r : Tree) (h : Odd (l.size+r.size)) :
    Odd l.size ∨ Odd r.size := by
  by_cases hl : Odd l.size
  · exact Or.inl hl
  · apply Or.inr
    apply (Nat.odd_add'.mp h).mpr
    exact (Nat.not_odd_iff_even).mp hl

private theorem odd_children_ne (l r : Tree) (h : Odd (l.size+r.size)) :
    l.size ≠ r.size := by
  obtain ⟨k, hk⟩ := h
  omega

theorem odd_bound_aux (t : Tree) (ho : Odd t.size) :
    t.size = 1 ∨ 1 ≤ t.raw := by
  induction t with
  | leaf => exact Or.inl rfl
  | fork l r hl hr =>
    have hl0 := l.raw_nonneg
    have hr0 := r.raw_nonneg
    have ht := toll_nonneg l.size r.size
    have h : Odd (l.size+r.size) := ho
    have hne := odd_children_ne l r h
    apply Or.inr
    rcases odd_child l r h with hd | hd
    · rcases hl hd with h1 | h2
      · have hl' := Tree.size_eq_one h1
        have hr' : 2 ≤ r.size := by have := r.size_pos; omega
        rw [Tree.raw, hl', Tree.raw, Tree.size, toll_leaf _ hr']
        linarith
      · rw [Tree.raw]
        linarith
    · rcases hr hd with h1 | h2
      · have hr' := Tree.size_eq_one h1
        have hl' : 2 ≤ l.size := by have := l.size_pos; omega
        rw [Tree.raw, hr', Tree.raw, Tree.size, toll_comm l.size 1, toll_leaf _ hl']
        linarith
      · rw [Tree.raw]
        linarith

theorem odd_bound (t : Tree) (hn : 3 ≤ t.size) (ho : Odd t.size) : 1 ≤ t.raw :=
  (odd_bound_aux t ho).resolve_left (by omega)

theorem odd_equality (t : Tree) (hn : 3 ≤ t.size) (ho : Odd t.size) :
    t.raw = 1 ↔ ∃ k, t.code = (Tree.fork .leaf (perfect k)).code := by
  constructor
  · intro ht
    cases t with
    | leaf => simp [Tree.raw] at ht
    | fork l r =>
      have h : Odd (l.size+r.size) := ho
      have hp := toll_pos_of_ne l.size_pos r.size_pos (odd_children_ne l r h)
      have hL := l.raw_nonneg
      have hR := r.raw_nonneg
      simp only [Tree.raw] at ht
      rcases odd_child l r h with hodd | hodd
      · rcases odd_bound_aux l hodd with hl | hl
        · have hr : 2 ≤ r.size := by
            have hsize : 3 ≤ l.size+r.size := hn
            omega
          rw [Tree.size_eq_one hl, Tree.raw, Tree.size, toll_leaf _ hr, zero_add] at ht
          obtain ⟨k, hk⟩ := perfect_of_raw_eq_zero r (by linarith)
          exact ⟨k, by rw [Tree.size_eq_one hl, hk]⟩
        · linarith
      · rcases odd_bound_aux r hodd with hr | hr
        · have hl : 2 ≤ l.size := by
            have hsize : 3 ≤ l.size+r.size := hn
            omega
          rw [Tree.size_eq_one hr, Tree.raw, Tree.size, toll_comm l.size 1,
            toll_leaf _ hl, add_zero] at ht
          obtain ⟨k, hk⟩ := perfect_of_raw_eq_zero l (by linarith)
          refine ⟨k, ?_⟩
          rw [Tree.size_eq_one hr, hk]
          exact Tree.code_fork_comm _ _
        · linarith
  · rintro ⟨k,hk⟩
    have hs := Tree.size_of_code_eq hk
    have hp : 2 ≤ (perfect k).size := by
      change t.size = 1+(perfect k).size at hs
      omega
    rw [Tree.raw_of_code_eq hk, Tree.raw, Tree.raw, Tree.size, raw_perfect, toll_leaf _ hp, zero_add, zero_add]

private def ratio (n : ℕ) : ℚ := (n : ℚ) / (3*(n-2) : ℕ)

private theorem ratio_strict {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) :
    ratio n < ratio m := by
  have hm' : (2 : ℚ) < m := by exact_mod_cast (show 2 < m by omega)
  have hn' : (2 : ℚ) < n := by exact_mod_cast (show 2 < n by omega)
  have hmn' : (m : ℚ) < n := by exact_mod_cast hmn
  rw [ratio, ratio, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ m)]
  norm_num only [Nat.cast_ofNat]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hmn']

private theorem toll_ge_ratio {a b : ℕ} (ha : 0 < a) (hab : 2*a ≤ b) :
    ratio (a+b) ≤ toll a b ∧ (toll a b = ratio (a+b) ↔ b = 2*a) := by
  have h₁ : a ≤ b := by omega
  have hs : 0 < ((a+b-2 : ℕ) : ℚ) := by exact_mod_cast (show 0 < a+b-2 by omega)
  have h₂ : 2*(a : ℚ) ≤ b := by exact_mod_cast hab
  rw [ratio, toll, max_eq_right h₁, min_eq_left h₁, Nat.cast_sub h₁,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, ← div_div]
  constructor
  · apply (div_le_div_iff_of_pos_right hs).mpr
    linarith
  · rw [div_left_inj₀ hs.ne']
    constructor
    · intro h
      have h' : (b : ℚ) = 2*(a : ℚ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (b : ℚ) = 2*(a : ℚ) := by exact_mod_cast h
      linarith

private theorem perfect_split (l r : Tree) (i j : ℕ)
    (hl : l.size = 2^i) (hr : r.size = 2^j) (hij : i < j) :
    ratio (l.size+r.size) ≤ (Tree.fork l r).raw ∧
    ((Tree.fork l r).raw = ratio (l.size+r.size) →
      (Tree.fork l r).code = (Tree.fork (perfect i) (perfect (i+1))).code) := by
  have hpow : (2:ℕ)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : 2*l.size ≤ r.size := by
    rw [hl,hr]
    simpa only [pow_succ, Nat.mul_comm] using hpow
  obtain ⟨hbound, heq⟩ := toll_ge_ratio l.size_pos hsize
  have hL := l.raw_nonneg
  have hR := r.raw_nonneg
  constructor
  · simp only [Tree.raw]
    linarith
  · intro ht
    simp only [Tree.raw] at ht
    obtain ⟨k,hk⟩ := perfect_of_raw_eq_zero l (by linarith)
    obtain ⟨m,hm⟩ := perfect_of_raw_eq_zero r (by linarith)
    have he : r.size = 2*l.size := heq.mp (by linarith)
    have hk' : k = i := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
      (by simpa only [hk,size_perfect] using hl)
    have hm' : m = i+1 := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
      (by simpa only [hm,size_perfect,hl,pow_succ,Nat.mul_comm] using he)
    rw [hk,hm,hk',hm']

private theorem imperfect_aux (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    ratio t.size ≤ t.raw ∧
    (t.raw = ratio t.size → ∃ k, t.code = (Tree.fork (perfect k) (perfect (k+1))).code) := by
  classical
  induction t with
  | leaf => simp [Tree.size] at hn
  | fork l r ihL ihR =>
    have hLsize := l.size_pos
    have hRsize := r.size_pos
    have hLraw := l.raw_nonneg
    have hRraw := r.raw_nonneg
    change (∀ k : ℕ, l.size+r.size≠2^k) at hp
    have hnonneg := toll_nonneg l.size r.size
    have strict (h : ratio (l.size+r.size) < (Tree.fork l r).raw) :
        ratio (l.size+r.size) ≤ (Tree.fork l r).raw ∧
        ((Tree.fork l r).raw = ratio (l.size+r.size) → ∃ k,
          (Tree.fork l r).code = (Tree.fork (perfect k) (perfect (k+1))).code) :=
      ⟨h.le, fun he => (h.ne he.symm).elim⟩
    change ratio (l.size+r.size) ≤ (Tree.fork l r).raw ∧ _
    rcases em (∃ i : ℕ, l.size=2^i) with ⟨i,hi⟩ | hl
    · rcases em (∃ j : ℕ, r.size=2^j) with ⟨j,hj⟩ | hr
      · have hne : i ≠ j := by
          intro h
          exact hp (j+1) (by rw [hi,hj,h,pow_succ,Nat.mul_two])
        rcases lt_or_gt_of_ne hne with hij | hji
        · obtain ⟨hb,he⟩ := perfect_split l r i j hi hj hij
          exact ⟨hb, fun h => ⟨i,he h⟩⟩
        · obtain ⟨hb,he⟩ := perfect_split r l j i hj hi hji
          have hs : (Tree.fork r l).raw = (Tree.fork l r).raw := by
            simp only [Tree.raw, toll_comm r.size l.size, add_comm r.raw l.raw]
          rw [hs, add_comm r.size l.size] at hb he
          exact ⟨hb, fun h => ⟨j,(Tree.code_fork_comm _ _).trans (he h)⟩⟩
      · have hnR : 3 ≤ r.size := by
          have h₀ := not_exists.mp hr 0
          have h₁ := not_exists.mp hr 1
          norm_num at h₀ h₁
          omega
        have hb := (ihR hnR (not_exists.mp hr)).1
        have he := ratio_strict hnR (show r.size < l.size+r.size by omega)
        apply strict
        simp only [Tree.raw]
        linarith
    · have hnL : 3 ≤ l.size := by
        have h₀ := not_exists.mp hl 0
        have h₁ := not_exists.mp hl 1
        norm_num at h₀ h₁
        omega
      have hb := (ihL hnL (not_exists.mp hl)).1
      have he := ratio_strict hnL (show l.size < l.size+r.size by omega)
      apply strict
      simp only [Tree.raw]
      linarith

theorem imperfect_bound (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    (t.size : ℚ)/(3*(t.size-2) : ℕ) ≤ t.raw :=
  (imperfect_aux t hn hp).1

theorem imperfect_equality (t : Tree) (hn : 3≤t.size) (hp : ∀ k : ℕ, t.size≠2^k) :
    t.raw=(t.size : ℚ)/(3*(t.size-2) : ℕ) ↔
      ∃ k, t.code=(Tree.fork (perfect k) (perfect (k+1))).code := by
  refine ⟨(imperfect_aux t hn hp).2, ?_⟩
  rintro ⟨k,hk⟩
  have hs := Tree.size_of_code_eq hk
  have hr := Tree.raw_of_code_eq hk
  rw [Tree.size,size_perfect,size_perfect] at hs
  rw [Tree.raw,raw_perfect,raw_perfect,zero_add, size_perfect,size_perfect] at hr
  rw [hr,hs]
  have hpow : 2*(2^k : ℕ) = 2^(k+1) := by rw [pow_succ,Nat.mul_comm]
  have h := toll_ge_ratio (show 0 < (2:ℕ)^k by positivity) hpow.le
  simpa only [zero_add, ratio] using h.2.mpr hpow.symm

end I2Min
