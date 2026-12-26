import BroomToric.Defs

/-! Source-reviewed, uncompiled proof draft. See `README.md` for the exact boundary. -/
namespace BroomToric

@[simp] theorem score_zero {α : Type*} (f : α → ℕ) : score f 0 = 0 := by
  simp [score]

@[simp] theorem score_cons {α : Type*} (f : α → ℕ) (x : α) (M : Multiset α) :
    score f (x ::ₘ M) = f x + score f M := by
  simp [score]

@[simp] theorem score_add {α : Type*} (f : α → ℕ) (M N : Multiset α) :
    score f (M + N) = score f M + score f N := by
  simp [score, Multiset.map_add]

@[simp] theorem score_singleton {α : Type*} (f : α → ℕ) (x : α) :
    score f {x} = f x := by simp [score]

@[simp] theorem score_replicate {α : Type*} (f : α → ℕ) (n : ℕ) (x : α) :
    score f (Multiset.replicate n x) = n * f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [Multiset.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem grade_add (m : ℕ) (M N : Monomial) :
    grade m (M + N) = grade m M + grade m N := by
  simp [grade, score_add]

private theorem column_total (m : ℕ) (x : Atom) (h : index x ≤ m) :
    w00 m x + w01 x + w10 m x + w11 x = m + 1 := by
  cases x <;> simp only [index, w00, w01, w10, w11] at * <;> omega

/-- The degree coordinate is redundant for the actual finite configuration. -/
theorem transition_total (m : ℕ) (M : Monomial) : Allowed m M →
    score (w00 m) M + score w01 M + score (w10 m) M + score w11 M =
      (m + 1) * M.card := by
  induction M using Multiset.induction_on with
  | empty => intro _; simp
  | cons x M ih =>
      intro h
      have hx := column_total m x (h x (by simp))
      have ht : Allowed m M := fun y hy => h y (by simp [hy])
      have hi := ih ht
      simp only [score_cons, Multiset.card_cons, Nat.mul_add, Nat.mul_one]
      omega

theorem degree_determined (m : ℕ) (M N : Monomial)
    (hM : Allowed m M) (hN : Allowed m N)
    (h00 : score (w00 m) M = score (w00 m) N)
    (h01 : score w01 M = score w01 N)
    (h10 : score (w10 m) M = score (w10 m) N)
    (h11 : score w11 M = score w11 N) : M.card = N.card := by
  have h := transition_total m M hM
  have k := transition_total m N hN
  have he : (m + 1) * M.card = (m + 1) * N.card := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) he

@[simp] private theorem score00_D (m : ℕ) (L : Multiset ℕ) :
    score (w00 m) (L.map Atom.D) = 0 := by
  induction L using Multiset.induction_on <;> simp [*, w00]

@[simp] private theorem score01_D (L : Multiset ℕ) :
    score w01 (L.map Atom.D) = 0 := by
  induction L using Multiset.induction_on <;> simp [*, w01]

@[simp] private theorem score11_D (L : Multiset ℕ) :
    score w11 (L.map Atom.D) = L.sum + L.card := by
  induction L using Multiset.induction_on <;>
    simp [*, w11, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A zero 01-count forces all variables into one explicit face. -/
private theorem face_decomposition (M : Monomial) : score w01 M = 0 →
    ∃ a b : ℕ, ∃ L : Multiset ℕ,
      M = Multiset.replicate a (.A 0) + Multiset.replicate b (.B 0) + L.map Atom.D := by
  induction M using Multiset.induction_on with
  | empty => intro _; exact ⟨0, 0, 0, by simp⟩
  | cons x M ih =>
      intro h
      have hh : w01 x + score w01 M = 0 := by simpa only [score_cons] using h
      have hx : w01 x = 0 := by omega
      have ht : score w01 M = 0 := by omega
      obtain ⟨a, b, L, hM⟩ := ih ht
      cases x with
      | A k =>
          have hk : k = 0 := by simpa [w01] using hx
          subst k
          exact ⟨a + 1, b, L, by simp [hM, Multiset.replicate_succ]⟩
      | B k =>
          have hk : k = 0 := by simpa [w01] using hx
          subst k
          exact ⟨a, b + 1, L, by simp [hM, Multiset.replicate_succ]⟩
      | C k => simp [w01] at hx
      | D k => exact ⟨a, b, k ::ₘ L, by simp [hM]⟩

private theorem allowed_right (m q : ℕ) (hq : q ≤ m) :
    Allowed m (rightMonomial m q) := by
  intro x hx
  simp only [rightMonomial, Multiset.mem_add, Multiset.mem_replicate,
    Multiset.mem_singleton] at hx
  rcases hx with ⟨_, rfl⟩ | rfl <;> simp [index, hq]

private theorem allowed_left (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
    Allowed m (leftMonomial m i j) := by
  intro x hx
  simp only [leftMonomial, Multiset.mem_add, Multiset.mem_replicate,
    Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with ⟨_, rfl⟩ | rfl | rfl <;> simp [index, hi, hj]

@[simp] private theorem grade_right (m q : ℕ) :
    grade m (rightMonomial m q) =
      (m + 2, m * (m + 1), 0, m + 1 + (m - q), q + 1) := by
  simp [grade, rightMonomial, w00, w01, w10, w11,
    Nat.add_assoc, Nat.mul_comm]
  constructor
  · ring
  · omega

@[simp] private theorem grade_left (m i j : ℕ) :
    grade m (leftMonomial m i j) =
      (m + 2, m * (m + 1), 0, (m - i) + (m - j), i + j + 2) := by
  simp [grade, leftMonomial, w00, w01, w10, w11,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm]

/-- Witness for Paper Theorem 1: the right side is in the claimed fiber. -/
theorem right_in_fiber (m q : ℕ) (hq : q ≤ m) :
    InFiber m q (rightMonomial m q) := by
  refine ⟨allowed_right m q hq, ?_⟩
  have h10 : m + 1 + (m - q) = 2 * m - q + 1 := by omega
  simp [grade_right, target, h10]

/-- Witness for Paper Theorem 1: every indicated left side is in the same fiber. -/
theorem left_in_fiber (m q i j : ℕ) (hq : q ≤ m) (hij : i + j + 1 = q) :
    InFiber m q (leftMonomial m i j) := by
  have hi : i ≤ m := by omega
  have hj : j ≤ m := by omega
  refine ⟨allowed_left m i j hi hj, ?_⟩
  have h10 : (m - i) + (m - j) = 2 * m - q + 1 := by omega
  have h11 : i + j + 2 = q + 1 := by omega
  simp [grade_left, target, h10, h11]

/-- Paper Theorem 1: the entire compressed fiber, for every broom size and q. -/
theorem fiber_classification (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (M : Monomial) :
    InFiber m q M ↔ M = rightMonomial m q ∨
      ∃ i j : ℕ, i + j + 1 = q ∧ M = leftMonomial m i j := by
  constructor
  · rintro ⟨_, hg⟩
    have hh : M.card = m + 2 ∧ score (w00 m) M = m * (m + 1) ∧
        score w01 M = 0 ∧ score (w10 m) M = 2 * m - q + 1 ∧
        score w11 M = q + 1 := by
      simpa only [grade, target, Prod.mk.injEq] using hg
    rcases hh with ⟨hc, h00, h01, _, h11⟩
    obtain ⟨a, b, L, rfl⟩ := face_decomposition M h01
    simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_map] at hc
    simp only [score_add, score_replicate, score00_D, w00, Nat.sub_zero,
      Nat.add_zero] at h00
    simp only [score_add, score_replicate, score11_D, w11, Nat.mul_zero,
      Nat.zero_add] at h11
    have hab : m ≤ a + b := by
      by_contra h
      have hlt : a + b < m := by omega
      have hbnd : a * (m + 1) + b * m ≤ (m + 1) * (a + b) := by nlinarith
      have hmul := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < m + 1)
      nlinarith
    have hdle : L.card ≤ 2 := by omega
    have hdpos : 0 < L.card := by
      by_contra h
      have hz : L = 0 := Multiset.card_eq_zero.mp (by omega)
      simp [hz] at h11
    have hd : L.card = 1 ∨ L.card = 2 := by omega
    rcases hd with hd | hd
    · obtain ⟨k, rfl⟩ := Multiset.card_eq_one.mp hd
      simp only [Multiset.card_singleton] at hc
      simp only [Multiset.sum_singleton, Multiset.card_singleton] at h11
      have hs : a + b = m + 1 := by omega
      have hm := congrArg (fun t : ℕ => m * t) hs
      have ha : a = 0 := by nlinarith
      have hb : b = m + 1 := by omega
      have hk : k = q := by omega
      left
      simp [ha, hb, hk, rightMonomial]
    · obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hd
      simp only [Multiset.card_pair] at hc
      simp only [Multiset.sum_pair, Multiset.card_pair] at h11
      have hs : a + b = m := by omega
      have hm := congrArg (fun t : ℕ => m * t) hs
      have ha : a = m := by nlinarith
      have hb : b = 0 := by omega
      right
      refine ⟨i, j, by omega, ?_⟩
      simp [ha, hb, leftMonomial]
  · rintro (rfl | ⟨i, j, hij, rfl⟩)
    · exact right_in_fiber m q hqm
    · exact left_in_fiber m q i j hqm hij

private theorem no_common_atom (m q i j : ℕ) (hij : i + j + 1 = q) (x : Atom) :
    ¬(x ∈ rightMonomial m q ∧ x ∈ leftMonomial m i j) := by
  rintro ⟨hr, hl⟩
  simp only [rightMonomial, Multiset.mem_add, Multiset.mem_replicate,
    Multiset.mem_singleton] at hr
  rcases hr with ⟨_, rfl⟩ | rfl
  · simpa [leftMonomial, Multiset.mem_replicate] using hl
  · have he : q = i ∨ q = j := by
      simpa [leftMonomial, Multiset.mem_replicate] using hl
    omega

private theorem common_context_zero (m q i j : ℕ) (hij : i + j + 1 = q)
    (W U V : Monomial) (hR : rightMonomial m q = W + U)
    (hL : leftMonomial m i j = W + V) : W = 0 := by
  by_contra hn
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
  have hr : x ∈ rightMonomial m q := by rw [hR]; exact Multiset.mem_add.mpr (.inl hx)
  have hl : x ∈ leftMonomial m i j := by rw [hL]; exact Multiset.mem_add.mpr (.inl hx)
  exact no_common_atom m q i j hij x ⟨hr, hl⟩

/-- Paper Theorem 2(a): the right monomial cannot leave by a smaller move. -/
theorem small_step_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallStep m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  rcases h with ⟨W, U, V, hX, hY, _, hAY, hUV, hsmall⟩
  have hg : grade m (rightMonomial m q) = grade m Y := by
    rw [hX, hY, grade_add, grade_add, hUV]
  have hFY : InFiber m q Y :=
    ⟨hAY, hg.symm.trans (right_in_fiber m q hqm).2⟩
  rcases (fiber_classification m q hq1 hqm Y).mp hFY with hR | ⟨i, j, hij, hL⟩
  · exact hR
  · have hW : W = 0 := common_context_zero m q i j hij W U V hX (hL.symm.trans hY)
    have hcard := congrArg Multiset.card hX
    simp [hW, rightMonomial] at hcard
    omega

/-- Paper Theorem 2(b): arbitrary finite chains of smaller moves remain trapped. -/
theorem small_chain_from_right (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (Y : Monomial) (h : SmallChain m (rightMonomial m q) Y) :
    Y = rightMonomial m q := by
  induction h with
  | refl => rfl
  | @tail X Y hXY hstep ih =>
      exact small_step_from_right m q hq1 hqm Y (by simpa [ih] using hstep)

private theorem right_ne_left (m q i j : ℕ) :
    rightMonomial m q ≠ leftMonomial m i j := by
  intro h
  have hh := congrArg (Multiset.count (.B 0)) h
  simp [rightMonomial, leftMonomial, Multiset.count_replicate] at hh

/-- Paper Theorem 2(c): the complete fiber is disconnected below degree n. -/
theorem no_small_chain (m q i j : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) :
    ¬SmallChain m (rightMonomial m q) (leftMonomial m i j) := by
  intro h
  exact right_ne_left m q i j (small_chain_from_right m q hq1 hqm _ h).symm

/-- Paper Theorem 2(d): all left-side monomials are joined by a quadratic move. -/
theorem left_small_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    SmallStep m (leftMonomial m i j) (leftMonomial m k l) := by
  have hI := left_in_fiber m q i j hqm hij
  have hK := left_in_fiber m q k l hqm hkl
  refine ⟨Multiset.replicate m (.A 0), {.D i, .D j}, {.D k, .D l},
    rfl, rfl, hI.1, hK.1, ?_, ?_⟩
  · have he : grade m (leftMonomial m i j) = grade m (leftMonomial m k l) :=
      hI.2.trans hK.2.symm
    simp only [leftMonomial, grade_add] at he
    exact add_left_cancel he
  · simp only [Multiset.card_pair]
    omega

/-- Paper Theorem 2(d): the connecting move has exactly degree two. -/
theorem left_degree_two_step (m q i j k l : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hij : i + j + 1 = q) (hkl : k + l + 1 = q) :
    StepAtDegree m 2 (leftMonomial m i j) (leftMonomial m k l) := by
  have hI := left_in_fiber m q i j hqm hij
  have hK := left_in_fiber m q k l hqm hkl
  refine ⟨Multiset.replicate m (.A 0), {.D i, .D j}, {.D k, .D l},
    rfl, rfl, hI.1, hK.1, ?_, ?_⟩
  · have he : grade m (leftMonomial m i j) = grade m (leftMonomial m k l) :=
      hI.2.trans hK.2.symm
    simp only [leftMonomial, grade_add] at he
    exact add_left_cancel he
  · simp

/-- The q=1 fiber consists of exactly two coprime monomials. -/
theorem two_point_fiber (m : ℕ) (hm : 1 ≤ m) (M : Monomial) :
    InFiber m 1 M ↔ M = rightMonomial m 1 ∨ M = leftMonomial m 0 0 := by
  rw [fiber_classification m 1 (by omega) hm]
  constructor
  · rintro (h | ⟨i, j, hij, h⟩)
    · exact .inl h
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      exact .inr (by simpa [hi, hj] using h)
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨0, 0, by omega, h⟩

/-- The q=2 fiber is also two-point, allowing for exchange of the two D factors. -/
theorem second_two_point_fiber (m : ℕ) (hm : 2 ≤ m) (M : Monomial) :
    InFiber m 2 M ↔ M = rightMonomial m 2 ∨ M = leftMonomial m 0 1 := by
  rw [fiber_classification m 2 (by omega) hm]
  constructor
  · rintro (h | ⟨i, j, hij, h⟩)
    · exact .inl h
    · have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr h
      · have hs : leftMonomial m 1 0 = leftMonomial m 0 1 := by
          unfold leftMonomial
          rw [Multiset.pair_comm (Atom.D 1) (Atom.D 0)]
        exact .inr (h.trans hs)
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨0, 1, by omega, h⟩

/-- Different q give different transition-count multidegrees. -/
theorem target_injective (m : ℕ) : Function.Injective (target m) := by
  intro q r h
  have hh := congrArg (fun g : Grade => g.2.2.2.2) h
  simp only [target] at hh
  omega

/-- The m obstructed fibers and their state-swapped copies are disjoint. -/
theorem target_ne_flipped (m q r : ℕ) (hr : r ≤ m) :
    target m q ≠ flipGrade (target m r) := by
  intro h
  have hh := congrArg (fun g : Grade => g.2.2.1) h
  simp only [target, flipGrade] at hh
  omega

end BroomToric
