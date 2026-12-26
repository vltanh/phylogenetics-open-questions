import GreedyTrace.Defs

open scoped BigOperators

namespace GreedyTrace

lemma localScore_le_two {n : ℕ} (A : Alignment n) {i : ℕ} (hi : i < n) :
    localScore A i ≤ 2 := by
  have hy : A.y 0 < A.y (i + 1) := A.y_mono (by omega) (by omega)
  unfold localScore
  split_ifs <;> omega

lemma local_sum_le {n : ℕ} (A : Alignment n) :
    (∑ i ∈ Finset.range n, localScore A i) ≤ 2 * n := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact localScore_le_two A (Finset.mem_range.mp hi)
    _ = 2 * n := by simp [Nat.mul_comm]

lemma local_zero_of_anchors {n : ℕ} (A : Alignment n)
    (hp : A.x n = A.z0) (hq : A.y 0 = A.z1) {i : ℕ} (hi : i < n) :
    localScore A i = 0 := by
  have hx := A.x_mono hi (le_refl n)
  have hy : A.y 0 < A.y (i + 1) := A.y_mono (by omega) (by omega)
  have hz := A.z_mono
  have h1 : A.x i ≠ A.y (i + 1) := by omega
  have h2 : A.x i ≠ A.y 0 := by omega
  simp [localScore, h1, h2]

lemma local_zero_of_first_bridge {n : ℕ} (A : Alignment n)
    (hp : A.x n = A.z0) (hr : A.y 0 = A.z0) {i : ℕ} (hi : i < n) :
    localScore A i = 0 := by
  have hx := A.x_mono hi (le_refl n)
  have hy : A.y 0 < A.y (i + 1) := A.y_mono (by omega) (by omega)
  have h1 : A.x i ≠ A.y (i + 1) := by omega
  have h2 : A.x i ≠ A.y 0 := by omega
  simp [localScore, h1, h2]

/-- Every ordinary alignment is bounded, not just one proposed trace. -/
theorem score_bound {n : ℕ} (A : Alignment n) :
    score A ≤ max (2 * n + 4) 8 := by
  have hsum := local_sum_le A
  have hz := A.z_mono
  by_cases hp : A.x n = A.z0
  · by_cases hq : A.y 0 = A.z1
    · have hs : (∑ i ∈ Finset.range n, localScore A i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact local_zero_of_anchors A hp hq (Finset.mem_range.mp hi)
      have heq : score A = 8 := by simp [score, hs, hp, hq, hz.ne']
      rw [heq]
      exact le_max_right _ _
    · by_cases hr : A.y 0 = A.z0
      · have hs : (∑ i ∈ Finset.range n, localScore A i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact local_zero_of_first_bridge A hp hr (Finset.mem_range.mp hi)
        simp only [score, hs, if_pos hp, if_neg hq, if_pos hr]
        omega
      · simp only [score, if_pos hp, if_neg hq, if_neg hr]
        omega
  · by_cases hq : A.y 0 = A.z1
    · have hr : A.y 0 ≠ A.z0 := by omega
      simp only [score, if_neg hp, if_pos hq, if_neg hr]
      omega
    · by_cases hr : A.y 0 = A.z0
      · simp only [score, if_neg hp, if_neg hq, if_pos hr]
        omega
      · simp only [score, if_neg hp, if_neg hq, if_neg hr]
        omega

theorem good_score (n : ℕ) : score (goodAlignment n) = 2 * n + 4 := by
  have hterm : ∀ i, localScore (goodAlignment n) i = 2 := by
    intro i
    simp [localScore, goodAlignment]
  simp only [score, hterm]
  simp [goodAlignment, Nat.mul_comm]

theorem bad_score (n : ℕ) : score (badAlignment n) = 8 := by
  have hs : (∑ i ∈ Finset.range n, localScore (badAlignment n) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact local_zero_of_anchors (badAlignment n) rfl rfl (Finset.mem_range.mp hi)
  rw [score, hs]
  simp [badAlignment]

theorem exact_optimum (n : ℕ) :
    IsGreatest (Set.range (@score n)) (max (2 * n + 4) 8) := by
  constructor
  · rcases le_total (2 * n + 4) 8 with h | h
    · exact ⟨badAlignment n, by simpa [max_eq_right h] using bad_score n⟩
    · exact ⟨goodAlignment n, by simpa [max_eq_left h] using good_score n⟩
  · rintro _ ⟨A, rfl⟩
    exact score_bound A

lemma row_mem {C : Finset Row} (h : C.Nonempty) :
    Row.x ∈ C ∨ Row.y ∈ C ∨ Row.z ∈ C := by
  rcases h with ⟨r, hr⟩
  cases r <;> aesop

lemma dead_local_loss (n : ℕ) (s : Frontier) (C : Finset Row) (hx : n ≤ s.x) :
    (∑ i ∈ Finset.range n,
      (edgeLoss s C (.x, i) (.y, i + 1) 2 +
       edgeLoss s C (.x, i) (.y, 0) 1)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have h : ¬s.x ≤ i := by have := Finset.mem_range.mp hi; omega
  simp [edgeLoss, cursor, h]

lemma dead_local_gain (n : ℕ) (s : Frontier) (C : Finset Row) (hx : n ≤ s.x) :
    (∑ i ∈ Finset.range n,
      (edgeGain s C (.x, i) (.y, i + 1) 2 +
       edgeGain s C (.x, i) (.y, 0) 1)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have h : s.x ≠ i := by have := Finset.mem_range.mp hi; omega
  simp [edgeGain, selected, cursor, h]

lemma before_x_loss {n i : ℕ} (hi : i < n) :
    loss n ⟨i, 0, 0⟩ {Row.x} = 3 := by
  have ht : ∀ j ∈ Finset.range n,
      edgeLoss ⟨i, 0, 0⟩ {Row.x} (.x, j) (.y, j + 1) 2 +
      edgeLoss ⟨i, 0, 0⟩ {Row.x} (.x, j) (.y, 0) 1 =
      if j = i then 3 else 0 := by
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [edgeLoss, selected, cursor]
    · have hij : i ≠ j := Ne.symm hji
      simp [edgeLoss, selected, cursor, hji, hij]
  have hs : (∑ j ∈ Finset.range n,
      (edgeLoss ⟨i, 0, 0⟩ {Row.x} (.x, j) (.y, j + 1) 2 +
       edgeLoss ⟨i, 0, 0⟩ {Row.x} (.x, j) (.y, 0) 1)) = 3 := by
    calc
      _ = ∑ j ∈ Finset.range n, if j = i then 3 else 0 :=
        Finset.sum_congr rfl ht
      _ = 3 := by simp [Finset.mem_range, hi]
  rw [loss, hs]
  simp [edgeLoss, selected, cursor, Nat.ne_of_lt hi]

lemma before_other_loss {n i : ℕ} (hi : i < n) (C : Finset Row)
    (h : Row.y ∈ C ∨ Row.z ∈ C) : 4 ≤ loss n ⟨i, 0, 0⟩ C := by
  rcases h with hy | hz
  · have he : edgeLoss ⟨i, 0, 0⟩ C (.y, 0) (.z, 1) 4 = 4 := by
      simp [edgeLoss, selected, cursor, hy]
    unfold loss
    rw [he]
    omega
  · have hne : i ≠ n := Nat.ne_of_lt hi
    have he : edgeLoss ⟨i, 0, 0⟩ C (.x, n) (.z, 0) 4 = 4 := by
      simp [edgeLoss, selected, cursor, hz, hne, Nat.le_of_lt hi]
    unfold loss
    rw [he]
    omega

theorem greedy_before {n i : ℕ} (hi : i < n) (C : Finset Row) :
    GreedyStep n ⟨i, 0, 0⟩ C ↔ C = {Row.x} := by
  have hleg : Legal n ⟨i, 0, 0⟩ {Row.x} := by
    constructor
    · simp
    · intro r hr
      have : r = Row.x := by simpa using hr
      subst r
      simp [cursor, rowLength]
      omega
  constructor
  · intro h
    have hm := h.2 _ hleg
    rw [before_x_loss hi] at hm
    have hy : Row.y ∉ C := by
      intro hy
      have := before_other_loss hi C (Or.inl hy)
      omega
    have hz : Row.z ∉ C := by
      intro hz
      have := before_other_loss hi C (Or.inr hz)
      omega
    have hx : Row.x ∈ C := by
      rcases row_mem h.1.1 with hx | hy' | hz'
      · exact hx
      · exact False.elim (hy hy')
      · exact False.elim (hz hz')
    ext r
    cases r <;> simp [hx, hy, hz]
  · rintro rfl
    refine ⟨hleg, ?_⟩
    intro D hD
    rw [before_x_loss hi]
    by_cases hy : Row.y ∈ D
    · have := before_other_loss hi D (Or.inl hy); omega
    by_cases hz : Row.z ∈ D
    · have := before_other_loss hi D (Or.inr hz); omega
    have hx : Row.x ∈ D := by
      rcases row_mem hD.1 with hx | hy' | hz'
      · exact hx
      · exact False.elim (hy hy')
      · exact False.elim (hz hz')
    have hD' : D = {Row.x} := by ext r; cases r <;> simp [hx, hy, hz]
    rw [hD', before_x_loss hi]

lemma before_gain (n i : ℕ) : gain n ⟨i, 0, 0⟩ {Row.x} = 0 := by
  simp [gain, edgeGain, selected, cursor]

lemma corner_loss (n : ℕ) (C : Finset Row) :
    loss n ⟨n, 0, 0⟩ C =
      (if (Row.x ∈ C ∧ Row.z ∉ C) ∨ (Row.z ∈ C ∧ Row.x ∉ C) then 4 else 0) +
      (if Row.y ∈ C then 4 else 0) +
      (if (Row.y ∈ C ∧ Row.z ∉ C) ∨ (Row.z ∈ C ∧ Row.y ∉ C) then 1 else 0) := by
  unfold loss
  rw [dead_local_loss n _ C (le_refl n)]
  simp [edgeLoss, selected, cursor]

theorem greedy_corner (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n, 0, 0⟩ C ↔ C = {Row.x, Row.z} := by
  have hleg : Legal n ⟨n, 0, 0⟩ {Row.x, Row.z} := by
    constructor
    · simp
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · simp [cursor, rowLength]
      · have : r = Row.z := by simpa using hr
        subst r
        simp [cursor, rowLength]
  constructor
  · intro h
    have hm := h.2 _ hleg
    have hn := row_mem h.1.1
    rw [corner_loss, corner_loss] at hm
    by_cases hx : Row.x ∈ C <;> by_cases hy : Row.y ∈ C <;>
      by_cases hz : Row.z ∈ C
    all_goals simp_all
    ext r
    cases r <;> simp_all
  · rintro rfl
    refine ⟨hleg, ?_⟩
    intro D hD
    have hn := row_mem hD.1
    rw [corner_loss, corner_loss]
    by_cases hx : Row.x ∈ D <;> by_cases hy : Row.y ∈ D <;>
      by_cases hz : Row.z ∈ D <;> simp_all

lemma corner_gain (n : ℕ) : gain n ⟨n, 0, 0⟩ {Row.x, Row.z} = 4 := by
  unfold gain
  rw [dead_local_gain n _ _ (le_refl n)]
  simp [edgeGain, selected, cursor]

lemma middle_loss (n : ℕ) (C : Finset Row) :
    loss n ⟨n + 1, 0, 1⟩ C =
      if (Row.y ∈ C ∧ Row.z ∉ C) ∨ (Row.z ∈ C ∧ Row.y ∉ C) then 4 else 0 := by
  unfold loss
  rw [dead_local_loss n _ C (by simp)]
  simp [edgeLoss, selected, cursor]

theorem greedy_middle (n : ℕ) (C : Finset Row) :
    GreedyStep n ⟨n + 1, 0, 1⟩ C ↔ C = {Row.y, Row.z} := by
  have hleg : Legal n ⟨n + 1, 0, 1⟩ {Row.y, Row.z} := by
    constructor
    · simp
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · simp [cursor, rowLength]
      · have : r = Row.z := by simpa using hr
        subst r
        simp [cursor, rowLength]
  constructor
  · intro h
    have hx : Row.x ∉ C := by
      intro hx
      have := h.1.2 Row.x hx
      simpa [cursor, rowLength] using this
    have hm := h.2 _ hleg
    have hn := row_mem h.1.1
    rw [middle_loss, middle_loss] at hm
    by_cases hy : Row.y ∈ C <;> by_cases hz : Row.z ∈ C
    all_goals simp_all
    ext r
    cases r <;> simp_all
  · rintro rfl
    refine ⟨hleg, ?_⟩
    intro D hD
    rw [middle_loss]
    simp

lemma middle_gain (n : ℕ) : gain n ⟨n + 1, 0, 1⟩ {Row.y, Row.z} = 4 := by
  unfold gain
  rw [dead_local_gain n _ _ (by simp)]
  simp [edgeGain, selected, cursor]

theorem greedy_tail {n j : ℕ} (C : Finset Row) :
    GreedyStep n ⟨n + 1, j, 2⟩ C ↔ j < n + 1 ∧ C = {Row.y} := by
  constructor
  · intro h
    have hx : Row.x ∉ C := by
      intro hx
      have := h.1.2 Row.x hx
      simpa [cursor, rowLength] using this
    have hz : Row.z ∉ C := by
      intro hz
      have := h.1.2 Row.z hz
      simpa [cursor, rowLength] using this
    have hy : Row.y ∈ C := by simpa [hx, hz] using row_mem h.1.1
    refine ⟨?_, ?_⟩
    · simpa [cursor, rowLength] using h.1.2 Row.y hy
    · ext r; cases r <;> simp [hx, hy, hz]
  · rintro ⟨hj, rfl⟩
    constructor
    · constructor
      · simp
      · intro r hr
        have : r = Row.y := by simpa using hr
        subst r
        simpa [cursor, rowLength] using hj
    · intro D hD
      have hzero : loss n ⟨n + 1, j, 2⟩ {Row.y} = 0 := by
        unfold loss
        rw [dead_local_loss n _ _ (Nat.le_succ n)]
        simp [edgeLoss, selected, cursor]
      rw [hzero]
      exact Nat.zero_le _

lemma tail_gain (n j : ℕ) : gain n ⟨n + 1, j, 2⟩ {Row.y} = 0 := by
  unfold gain
  rw [dead_local_gain n _ _ (Nat.le_succ n)]
  simp [edgeGain, selected, cursor]

inductive Phase (n : ℕ) : Frontier → Prop
  | before {i : ℕ} : i ≤ n → Phase n ⟨i, 0, 0⟩
  | middle : Phase n ⟨n + 1, 0, 1⟩
  | tail {j : ℕ} : j ≤ n + 1 → Phase n ⟨n + 1, j, 2⟩

def remaining (s : Frontier) : ℕ := if s.z = 0 then 8 else if s.z = 1 then 4 else 0

lemma phase_step {n : ℕ} {s : Frontier} {C : Finset Row}
    (hp : Phase n s) (h : GreedyStep n s C) :
    Phase n (advance s C) ∧ gain n s C + remaining (advance s C) = remaining s := by
  cases hp with
  | @before i hi =>
    by_cases hil : i < n
    · have hC := (greedy_before hil C).mp h
      subst C
      constructor
      · simpa [advance] using (Phase.before (n := n) (i := i + 1) (by omega))
      · simp [before_gain, remaining, advance]
    · have : i = n := by omega
      subst i
      have hC := (greedy_corner n C).mp h
      subst C
      constructor
      · simpa [advance] using (Phase.middle (n := n))
      · simp [corner_gain, remaining, advance]
  | middle =>
    have hC := (greedy_middle n C).mp h
    subst C
    constructor
    · simpa [advance] using (Phase.tail (n := n) (j := 1) (by omega))
    · simp [middle_gain, remaining, advance]
  | @tail j hj =>
    rcases (greedy_tail C).mp h with ⟨hjl, hC⟩
    subst C
    constructor
    · simpa [advance] using (Phase.tail (n := n) (j := j + 1) (by omega))
    · simp [tail_gain, remaining, advance]

lemma run_remaining {n : ℕ} {s : Frontier} {v : ℕ}
    (h : GreedyRun n s v) (hp : Phase n s) : v = remaining s := by
  revert hp
  induction h with
  | done => intro hp; simp [remaining]
  | step hs hr ih =>
    intro hp
    rcases phase_step hp hs with ⟨hp', heq⟩
    rw [ih hp']
    exact heq

theorem every_greedy_run {n v : ℕ} (h : GreedyRun n ⟨0, 0, 0⟩ v) : v = 8 := by
  simpa [remaining] using run_remaining h (Phase.before (Nat.zero_le n))

lemma tail_run (n j : ℕ) (hj : j ≤ n + 1) :
    GreedyRun n ⟨n + 1, j, 2⟩ 0 := by
  have aux : ∀ d j, j + d = n + 1 → GreedyRun n ⟨n + 1, j, 2⟩ 0 := by
    intro d
    induction d with
    | zero =>
      intro j h
      have : j = n + 1 := by omega
      subst j
      exact GreedyRun.done
    | succ d ih =>
      intro j h
      have hjl : j < n + 1 := by omega
      have hs := (greedy_tail (n := n) (j := j) {Row.y}).mpr ⟨hjl, rfl⟩
      have hr := ih (j + 1) (by omega)
      have hr' : GreedyRun n (advance ⟨n + 1, j, 2⟩ {Row.y}) 0 := by
        simpa [advance] using hr
      simpa [tail_gain] using GreedyRun.step hs hr'
  exact aux (n + 1 - j) j (by omega)

theorem exists_greedy_run (n : ℕ) : GreedyRun n ⟨0, 0, 0⟩ 8 := by
  have hm : GreedyRun n ⟨n + 1, 0, 1⟩ 4 := by
    have hs := (greedy_middle n {Row.y, Row.z}).mpr rfl
    have hr := tail_run n 1 (by omega)
    have hr' : GreedyRun n (advance ⟨n + 1, 0, 1⟩ {Row.y, Row.z}) 0 := by
      simpa [advance] using hr
    simpa [middle_gain] using GreedyRun.step hs hr'
  have hc : GreedyRun n ⟨n, 0, 0⟩ 8 := by
    have hs := (greedy_corner n {Row.x, Row.z}).mpr rfl
    have hr : GreedyRun n (advance ⟨n, 0, 0⟩ {Row.x, Row.z}) 4 := by
      simpa [advance] using hm
    simpa [corner_gain] using GreedyRun.step hs hr
  have aux : ∀ d i, i + d = n → GreedyRun n ⟨i, 0, 0⟩ 8 := by
    intro d
    induction d with
    | zero =>
      intro i h
      have : i = n := by omega
      subst i
      exact hc
    | succ d ih =>
      intro i h
      have hi : i < n := by omega
      have hs := (greedy_before hi {Row.x}).mpr rfl
      have hr := ih (i + 1) (by omega)
      have hr' : GreedyRun n (advance ⟨i, 0, 0⟩ {Row.x}) 8 := by
        simpa [advance] using hr
      simpa [before_gain] using GreedyRun.step hs hr'
  exact aux n 0 (by omega)

/-- Every proposed positive integer factor fails on an explicitly chosen instance. -/
theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      K * 8 < score (goodAlignment n) := by
  refine ⟨4 * K, exists_greedy_run _, ?_⟩
  rw [good_score]
  omega

theorem no_real_factor (c : ℝ) :
    ∃ n : ℕ, GreedyRun n ⟨0, 0, 0⟩ 8 ∧
      ∀ v : ℕ, GreedyRun n ⟨0, 0, 0⟩ v →
        c * (v : ℝ) < (score (goodAlignment n) : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt c
  obtain ⟨n, hr, hlt⟩ := no_constant_factor K
  refine ⟨n, hr, ?_⟩
  intro v hv
  have hv' := every_greedy_run hv
  subst v
  have hcast : (K : ℝ) * 8 < (score (goodAlignment n) : ℝ) := by
    exact_mod_cast hlt
  have hmul : c * 8 < (K : ℝ) * 8 :=
    mul_lt_mul_of_pos_right hK (by norm_num)
  simpa using lt_trans hmul hcast

end GreedyTrace
