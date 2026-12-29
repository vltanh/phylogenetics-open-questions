module

public import FullTripletDP.ChainDefs
public import FullTripletDP.Counting

@[expose] public section

namespace FullTripletDP

theorem plans_iff (n : ℕ) (p : LinkPlan) :
    p ∈ plans n ↔ p.a + p.b + p.c + p.d = n ∧ 0 < p.d ∧ p.d < n := by
  unfold plans
  simp only [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  refine Finset.mem_image.mpr ⟨(p.a, p.b, p.c, p.d), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range]
  omega

theorem best_recurrence (n : ℕ) :
    best n = (plans n).sup fun p => link p.a p.b p.c p.d + best p.d := by
  rw [best]
  refine Finset.sup_congr rfl ?_
  intro p hp
  simp only [dite_eq_left ((plans_iff n p).mp hp).2.2]

theorem best_upper (a b c d : ℕ) (spread : 0 < a + b + c) (pos : 0 < d) :
    link a b c d + best d ≤ best (a + b + c + d) := by
  rw [best_recurrence (a+b+c+d)]
  refine Finset.le_sup (f := fun p => link p.a p.b p.c p.d + best p.d) (b := LinkPlan.mk a b c d) ?_
  rw [plans_iff]
  exact ⟨rfl, pos, Nat.lt_add_of_pos_left spread⟩

theorem best_witness (n : ℕ) (h : 2 ≤ n) :
    ∃ a b c d, a + b + c + d = n ∧ 0 < d ∧ d < n ∧
      best n = link a b c d + best d := by
  have nonempty : (plans n).Nonempty := by
    refine ⟨⟨n - 1, 0, 0, 1⟩, (plans_iff _ _).mpr ?_⟩
    dsimp
    omega
  obtain ⟨p, hp, high⟩ := (plans n).exists_max_image
    (fun p => link p.a p.b p.c p.d + best p.d) nonempty
  obtain ⟨ht, hd, hl⟩ := (plans_iff _ _).mp hp
  refine ⟨p.a, p.b, p.c, p.d, ht, hd, hl, ?_⟩
  rw [best_recurrence]
  exact le_antisymm (Finset.sup_le high) (Finset.le_sup (f := fun p => link p.a p.b p.c p.d + best p.d) hp)

private theorem small_best (n : ℕ) (h : n ≤ 1) : best n = 0 := by
  rw [best_recurrence]
  have hempty : plans n = ∅ := by
    ext p
    simp only [plans_iff, Finset.notMem_empty, iff_false]
    omega
  simp [hempty]

private theorem link_le (a b c d : ℕ) :
    link a b c d + 2 * choose3 d ≤ 2 * choose3 (a + b + c + d) := by
  have hab : a * (b + c) ≤ choose2 (a + b + c) := by
    rw [Nat.add_assoc a, choose2_add]
    omega
  have hc : c * (choose2 a + a * b) ≤ choose3 (a + b + c) := by
    rw [choose3_add, choose2_add, Nat.mul_comm c]
    exact le_trans (Nat.mul_le_mul_right c (by omega : choose2 a + a * b ≤
      choose2 a + choose2 b + a * b)) (by omega)
  have hd := Nat.mul_le_mul_left d hab
  unfold link
  rw [choose3_add _ d]
  nlinarith only [hd, hc, Nat.zero_le (choose3 (a + b + c)),
    Nat.zero_le ((a + b + c) * choose2 d)]

theorem best_bound (n : ℕ) : best n ≤ 2 * choose3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h : n ≤ 1
      · rw [small_best n h]
        exact Nat.zero_le _
      obtain ⟨a, b, c, d, rfl, _, hd, he⟩ := best_witness n (by omega)
      rw [he]
      exact (Nat.add_le_add_left (ih d hd) _).trans (link_le a b c d)

theorem best_strict (n : ℕ) (h : 2 ≤ n) : best n < best (n + 1) := by
  obtain ⟨a, b, c, d, rfl, hd, hl, he⟩ := best_witness n h
  rw [he, show a + b + c + d + 1 = (a + 1) + b + c + d by omega]
  refine lt_of_lt_of_le (Nat.add_lt_add_right ?_ _) (best_upper _ _ _ _ (by omega) hd)
  unfold link
  rw [show a + 1 + b + c = a + b + c + 1 by omega, choose2, choose2]
  apply Nat.add_lt_add_of_lt_of_le
  · apply Nat.mul_lt_mul_of_pos_left _ hd
    have h := Nat.mul_le_mul_right (b + c) (by omega : a ≤ a + 1)
    omega
  · apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul_right b (by omega : a ≤ a + 1)
    omega

theorem best_mono : Monotone best := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n ≤ 1
  · rw [small_best n h]
    exact Nat.zero_le _
  exact (best_strict n (by omega)).le

theorem best_chain (n : ℕ) (pos : 0 < n) : Chain n (best n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases h : n ≤ 2
      · have hb := best_bound n
        interval_cases n <;> norm_num [choose3, choose2] at hb
        · rw [hb]
          exact Chain.leaf
        · rw [hb]
          exact Chain.cherry
      obtain ⟨a, b, c, d, rfl, hd, hl, he⟩ := best_witness n (by omega)
      have hs : 2 ≤ a + b + c := by
        by_contra! hsmall
        have hq : link a b c d = 0 := by
          unfold link
          have ha : a ≤ 1 := by omega
          have hb : b ≤ 1 := by omega
          have hc : c ≤ 1 := by omega
          interval_cases a <;> interval_cases b <;> interval_cases c <;>
            first | omega | simp [choose2]
        have grow := best_strict d (by omega)
        rw [show d + 1 = a + b + c + d by omega, he, hq, zero_add] at grow
        exact Nat.lt_irrefl _ grow
      rw [he]
      exact Chain.step a b c d _ hs hd (ih d hl hd)

theorem pair_scale (n : ℕ) :
    n * choose2 n = 3 * choose3 n + 2 * choose2 n ∧
    2 * choose2 n + n = n * n := by
  induction n with
  | zero => simp [choose2, choose3]
  | succ n ih =>
      rw [choose2, choose3]
      constructor <;> nlinarith [ih.1, ih.2]

theorem child_saving (d : ℕ) (u : Bud)
    (hl : 0 < u.1) (hr : u.1 ≤ d) (hu : u.2 ≤ best u.1) :
    u.2 ≤ d * choose2 u.1 ∧ (u.2 = d * choose2 u.1 → u = (1, 0)) := by
  have h := hu.trans (best_bound u.1)
  have hh := Nat.mul_le_mul_right (choose2 u.1) hr
  have he := (pair_scale u.1).1
  refine ⟨by omega, fun eq => ?_⟩
  have hz : choose2 u.1 = 0 := by omega
  have hp : u.1 = 1 := by
    by_contra! hf
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ u.1)
    rw [hk, Nat.add_comm, choose2] at hz
    omega
  exact Prod.ext hp (by simp [eq, hz])

end FullTripletDP
