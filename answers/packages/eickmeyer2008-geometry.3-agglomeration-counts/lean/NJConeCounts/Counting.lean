import NJConeCounts.Bridge

namespace NJConeCounts

/-- The combinatorial interleaving count used by the rooted hook formula. -/
theorem slots_card (a b : ℕ) : Fintype.card (Slots a b) = (a + b).choose a := by
  classical
  let e : Slots a b ≃ ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a) :=
    Equiv.subtypeEquivRight (fun S => by simp)
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  simp

theorem choose_factorials (a b : ℕ) :
    (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
  simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    Nat.add_choose_mul_factorial_mul_factorial b a

/-- Rooted shuffle count counts an actual finite type of event orders. -/
theorem count_eq_recCount (t : Branch) : t.count = t.recCount := by
  induction t with
  | empty =>
    let e : Branch.empty.Schedule ≃ Unit := Equiv.refl _
    rw [Branch.count, Fintype.card_congr e, Fintype.card_unit]
    rfl
  | node a b ha hb =>
    let e : (Branch.node a b).Schedule ≃ Slots a.size b.size × a.Schedule × b.Schedule :=
      Equiv.refl _
    rw [Branch.count, Fintype.card_congr e]
    simp only [Fintype.card_prod, slots_card, Branch.recCount]
    change (a.size + b.size).choose a.size * (a.count * b.count) = _
    rw [ha, hb]
    ring

theorem hook_positive (t : Branch) : 0 < t.hook := by
  induction t with
  | empty => simp [Branch.hook]
  | node a b ha hb => simp only [Branch.hook]; positivity

/-- Classical tree hook-length formula, proved here from the shuffle recursion. -/
theorem recCount_mul_hook (t : Branch) : t.recCount * t.hook = t.size.factorial := by
  induction t with
  | empty => simp [Branch.recCount, Branch.hook, Branch.size]
  | node a b ha hb =>
    simp only [Branch.recCount, Branch.hook, Branch.size]
    calc
      (a.size + b.size).choose a.size * a.recCount * b.recCount *
          ((a.size + b.size + 1) * a.hook * b.hook) =
          (a.size + b.size + 1) * ((a.size + b.size).choose a.size *
            (a.recCount * a.hook) * (b.recCount * b.hook)) := by ring
      _ = (a.size + b.size + 1) *
          ((a.size + b.size).choose a.size * a.size.factorial * b.size.factorial) := by
          rw [ha, hb]
      _ = (a.size + b.size + 1) * (a.size + b.size).factorial := by
          rw [choose_factorials]
      _ = (a.size + b.size + 1).factorial := (Nat.factorial_succ _).symm

theorem schedule_hook_formula (t : Branch) :
    Fintype.card t.Schedule * t.hook = t.size.factorial := by
  change t.count * t.hook = _
  rw [count_eq_recCount]
  exact recCount_mul_hook t

theorem root_hook_formula (a b c : Branch) :
    rootCount a b c * (a.hook * b.hook * c.hook) =
      (a.size + b.size + c.size).factorial := by
  calc
    rootCount a b c * (a.hook * b.hook * c.hook) =
      (a.size + b.size + c.size).choose a.size *
      (b.size + c.size).choose b.size *
      (a.recCount * a.hook) * (b.recCount * b.hook) * (c.recCount * c.hook) := by
        simp only [rootCount]; ring
    _ = (a.size + b.size + c.size).choose a.size *
      (b.size + c.size).choose b.size * a.size.factorial * b.size.factorial *
      c.size.factorial := by rw [recCount_mul_hook, recCount_mul_hook, recCount_mul_hook]
    _ = (a.size + (b.size + c.size)).choose a.size * a.size.factorial *
      ((b.size + c.size).choose b.size * b.size.factorial * c.size.factorial) := by
        simp only [Nat.add_assoc]; ring
    _ = (a.size + b.size + c.size).factorial := by
      rw [choose_factorials, choose_factorials]
      simp [Nat.add_assoc]

theorem edge_hook_formula (a b c d : Branch) :
    edgeCount a b c d * (a.hook * b.hook * c.hook * d.hook) =
      (a.size + b.size + c.size + d.size).factorial := by
  calc
    edgeCount a b c d * (a.hook * b.hook * c.hook * d.hook) =
      (a.size + b.size + c.size + d.size).choose (a.size + b.size) *
      ((a.size + b.size).choose a.size * (a.recCount * a.hook) *
        (b.recCount * b.hook)) *
      ((c.size + d.size).choose c.size * (c.recCount * c.hook) *
        (d.recCount * d.hook)) := by simp only [edgeCount]; ring
    _ = (a.size + b.size + c.size + d.size).choose (a.size + b.size) *
      (a.size + b.size).factorial * (c.size + d.size).factorial := by
        rw [recCount_mul_hook, recCount_mul_hook, recCount_mul_hook, recCount_mul_hook,
          choose_factorials, choose_factorials]
    _ = (a.size + b.size + c.size + d.size).factorial := by
      simpa [Nat.add_assoc] using choose_factorials (a.size + b.size) (c.size + d.size)

/-- All possible internal-root event positions are counted, not one chosen history. -/
theorem root_schedule_card (a b c : Branch) :
    Fintype.card (RootSchedule a b c) = rootCount a b c := by
  let e : RootSchedule a b c ≃ Slots a.size (b.size + c.size) × Slots b.size c.size ×
      a.Schedule × b.Schedule × c.Schedule := Equiv.refl _
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, slots_card]
  change (a.size + (b.size + c.size)).choose a.size *
    ((b.size + c.size).choose b.size * (a.count * (b.count * c.count))) = _
  rw [count_eq_recCount, count_eq_recCount, count_eq_recCount]
  simp only [rootCount, Nat.add_assoc]
  ring

/-- The classical root hook formula as an exact rational equality. -/
theorem root_count_division (a b c : Branch) :
    (rootCount a b c : ℚ) = ((a.size + b.size + c.size).factorial : ℚ) /
      ((a.hook : ℚ) * b.hook * c.hook) := by
  have ha := hook_positive a
  have hb := hook_positive b
  have hc := hook_positive c
  have hd : (a.hook : ℚ) * b.hook * c.hook ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  exact_mod_cast root_hook_formula a b c

/-- Sum over every root: the finite disjoint union of the rooted schedules. -/
theorem all_roots_count {ι : Type*} [Fintype ι] (a b c : ι → Branch) :
    Fintype.card (Σ i, RootSchedule (a i) (b i) (c i)) =
      ∑ i, rootCount (a i) (b i) (c i) := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  exact root_schedule_card _ _ _

/-- The actual cone quotient has the half-sum count, given the explicit
root-decomposition equivalence.  Constructing that representation from a general
external graph is the stated formalization boundary, not an implicit axiom. -/
theorem fixed_topology_cone_count {α : Type*} [LinearOrder α] [Fintype α]
    {ι : Type*} [Fintype ι] (k : ℕ) (E : Finset (α × α)) (a b c : ι → Branch)
    (root_decomposition : RawTrace k E ≃ Σ r, RootSchedule (a r) (b r) (c r)) :
    (Fintype.card (ConeTrace k E) : ℚ) = (1 / 2 : ℚ) *
      ∑ r, (((a r).size + (b r).size + (c r).size).factorial : ℚ) /
        (((a r).hook : ℚ) * (b r).hook * (c r).hook) := by
  classical
  have hc : 2 * Fintype.card (ConeTrace k E) =
      ∑ r, rootCount (a r) (b r) (c r) := calc
    _ = Fintype.card (RawTrace k E) := (raw_card_twice_cone_card k E).symm
    _ = Fintype.card (Σ r, RootSchedule (a r) (b r) (c r)) :=
      Fintype.card_congr root_decomposition
    _ = ∑ r, rootCount (a r) (b r) (c r) := all_roots_count a b c
  have hq : (2 : ℚ) * Fintype.card (ConeTrace k E) =
      ∑ r, (rootCount (a r) (b r) (c r) : ℚ) := by exact_mod_cast hc
  calc
    (Fintype.card (ConeTrace k E) : ℚ) = (1 / 2 : ℚ) *
        ∑ r, (rootCount (a r) (b r) (c r) : ℚ) := by linarith
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      exact root_count_division _ _ _

/-- Shah--Zaman rerooting identity, specialized to the binary internal skeleton. -/
theorem reroot_identity (a b c d : Branch) :
    rootCount a b (.node c d) * (c.size + d.size + 1) =
      rootCount c d (.node a b) * (a.size + b.size + 1) := by
  let H := a.hook * b.hook * c.hook * d.hook
  have hH : H ≠ 0 := by
    have ha := hook_positive a; have hb := hook_positive b
    have hc := hook_positive c; have hd := hook_positive d
    dsimp [H]; positivity
  apply mul_right_cancel₀ hH
  calc
    rootCount a b (.node c d) * (c.size + d.size + 1) * H =
      rootCount a b (.node c d) * (a.hook * b.hook * (Branch.node c d).hook) := by
        simp only [H, Branch.hook]; ring
    _ = (a.size + b.size + (Branch.node c d).size).factorial := root_hook_formula _ _ _
    _ = (c.size + d.size + (Branch.node a b).size).factorial := by
      simp only [Branch.size]; congr 1 <;> omega
    _ = rootCount c d (.node a b) * (c.hook * d.hook * (Branch.node a b).hook) :=
      (root_hook_formula _ _ _).symm
    _ = rootCount c d (.node a b) * (a.size + b.size + 1) * H := by
      simp only [H, Branch.hook]; ring

/-- Number of cones with a specified terminal edge, with no division or truncation. -/
theorem terminal_edge_identity (a b c d : Branch) :
    edgeCount a b c d * (a.size + b.size + c.size + d.size + 1) =
      rootCount a b (.node c d) * (c.size + d.size + 1) := by
  let H := a.hook * b.hook * c.hook * d.hook
  have hH : H ≠ 0 := by
    have ha := hook_positive a; have hb := hook_positive b
    have hc := hook_positive c; have hd := hook_positive d
    dsimp [H]; positivity
  apply mul_right_cancel₀ hH
  calc
    edgeCount a b c d * (a.size + b.size + c.size + d.size + 1) * H =
      (a.size + b.size + c.size + d.size + 1) * (edgeCount a b c d * H) := by ring
    _ = (a.size + b.size + c.size + d.size + 1) *
      (a.size + b.size + c.size + d.size).factorial := by
        rw [show edgeCount a b c d * H = _ from edge_hook_formula _ _ _ _]
    _ = (a.size + b.size + c.size + d.size + 1).factorial :=
      (Nat.factorial_succ _).symm
    _ = rootCount a b (.node c d) * (a.hook * b.hook * (Branch.node c d).hook) := by
      simpa [Branch.size, Nat.add_assoc] using (root_hook_formula a b (.node c d)).symm
    _ = rootCount a b (.node c d) * (c.size + d.size + 1) * H := by
      simp only [H, Branch.hook]; ring

/-- Subcubic degree-product lower bound; the graph inequality is Gao--Peng's. -/
theorem subcubic_degree_bound (b k : ℕ) : 2 ^ (k + 2 * b) ≤ 6 ^ b * 2 ^ k := by
  have hp : 4 ^ b ≤ 6 ^ b := Nat.pow_le_pow_left (by omega) b
  calc
    2 ^ (k + 2 * b) = 4 ^ b * 2 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    _ ≤ 6 ^ b * 2 ^ k := Nat.mul_le_mul_right _ hp

theorem subcubic_degree_bound_strict (b k : ℕ) (hb : 0 < b) :
    2 ^ (k + 2 * b) < 6 ^ b * 2 ^ k := by
  have hp : 4 ^ b < 6 ^ b := Nat.pow_lt_pow_left (by omega) (by omega)
  have hk : 0 < 2 ^ k := by positivity
  calc
    2 ^ (k + 2 * b) = 4 ^ b * 2 ^ k := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    _ < 6 ^ b * 2 ^ k := Nat.mul_lt_mul_of_pos_right hp hk

end NJConeCounts
