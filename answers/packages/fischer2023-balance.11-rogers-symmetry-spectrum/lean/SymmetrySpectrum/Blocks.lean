module

public import SymmetrySpectrum.Defs
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

@[expose] public section
namespace SymmetrySpectrum

private def expand : List ℕ → List ℕ
  | [] => []
  | d :: ds => List.replicate d 1 ++ (expand ds).map (2 * ·)

private theorem expand_length (ds : List ℕ) : (expand ds).length = ds.sum := by
  induction ds <;> simp_all [expand]

private theorem expand_sum (ds : List ℕ) : (expand ds).sum = Nat.ofDigits 2 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [expand, List.sum_append, List.sum_replicate, Nat.smul_one_eq_cast,
      Nat.cast_id, Nat.ofDigits_cons]
    have factor (xs : List ℕ) : (xs.map (2 * ·)).sum = 2 * xs.sum := by
      induction xs <;> simp_all [Nat.mul_add]
    rw [factor, ih]

private theorem expand_power (ds : List ℕ) (a : ℕ) (ha : a ∈ expand ds) : Power a := by
  induction ds generalizing a with
  | nil => simp [expand] at ha
  | cons d ds ih =>
    simp only [expand, List.mem_append, List.mem_map] at ha
    rcases ha with h | ⟨b, hb, rfl⟩
    · obtain rfl := List.eq_of_mem_replicate h
      exact ⟨0, rfl⟩
    · obtain ⟨k, rfl⟩ := ih b hb
      exact ⟨k + 1, by rw [pow_succ']⟩

private theorem expand_nodup (ds : List ℕ) (small : ∀ d ∈ ds, d ≤ 1) :
    (expand ds).Nodup := by
  induction ds with
  | nil => simp [expand]
  | cons d ds ih =>
    have hd : d ≤ 1 := small d (by simp)
    have rest : ((expand ds).map (2 * ·)).Nodup :=
      (ih (by intro x hx; exact small x (by simp [hx]))).map (by intro x y h; change 2*x=2*y at h; omega)
    interval_cases d
    · simpa [expand] using rest
    · simpa [expand, List.nodup_cons] using And.intro
        (show 1 ∉ (expand ds).map (2 * ·) by simp) rest

theorem power_pos {a : ℕ} (ha : Power a) : 0 < a := by
  obtain ⟨k, rfl⟩ := ha
  positivity

theorem weight_pos (n : ℕ) (hn : 0 < n) : 0 < weight n := by
  have hlen := expand_length (Nat.digits 2 n)
  have hsum := expand_sum (Nat.digits 2 n)
  rw [Nat.ofDigits_digits] at hsum
  by_contra! hz
  have empty : expand (Nat.digits 2 n) = [] := List.length_eq_zero_iff.mp (by
    change (Nat.digits 2 n).sum ≤ 0 at hz
    omega)
  rw [empty] at hsum
  simp_all

theorem weight_double (n : ℕ) : weight (n + n) = weight n := by
  by_cases h : n = 0
  · simp [h]
  have eq := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr h)
  simp only [zero_add] at eq
  unfold weight
  rw [← two_mul, eq]
  simp

theorem weight_subadd (a b : ℕ) : weight (a + b) ≤ weight a + weight b := by
  have fa (n : ℕ) : n.factorial.factorization 2 = n - weight n := by
    simpa [weight] using (Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two)
  have dvd := Nat.factorial_mul_factorial_dvd_factorial_add a b
  have order := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero)
    (a + b).factorial_ne_zero).mpr dvd
  have key := Finsupp.le_def.mp order 2
  rw [Nat.factorization_mul a.factorial_ne_zero b.factorial_ne_zero, Finsupp.add_apply,
    fa, fa, fa] at key
  have wa : weight a ≤ a := Nat.digit_sum_le 2 a
  have wb : weight b ≤ b := Nat.digit_sum_le 2 b
  have wab : weight (a + b) ≤ a + b := Nat.digit_sum_le 2 (a + b)
  omega

theorem weight_pow (k : ℕ) : weight (2^k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, weight_double, ih]

theorem power_iff_weight_one (n : ℕ) : Power n ↔ weight n = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact weight_pow k
  · intro h
    have hlen := expand_length (Nat.digits 2 n)
    change (Nat.digits 2 n).sum = 1 at h
    rw [h] at hlen
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have p := expand_power (Nat.digits 2 n) a (by rw [ha]; simp)
    have hsum := expand_sum (Nat.digits 2 n)
    rw [ha, Nat.ofDigits_digits] at hsum
    simpa using hsum ▸ p

theorem powers_distinct_sum (a b : ℕ) (pa : Power a) (pb : Power b) (hne : a ≠ b) :
    ¬ Power (a + b) := by
  obtain ⟨i, rfl⟩ := pa
  obtain ⟨j, rfl⟩ := pb
  intro ⟨k, hk⟩
  have strict : StrictMono (fun i : ℕ => (2 : ℕ)^i) :=
    pow_right_strictMono₀ (by decide)
  wlog hij : i < j generalizing i j
  · have hji : j < i := by
      by_contra! h
      have : i = j := by omega
      simp_all
    exact this j i (Ne.symm hne) (by simpa [Nat.add_comm] using hk) hji
  have lift : (2 : ℕ)^i < 2^j := strict hij
  have aPos : 0 < (2 : ℕ)^i := by positivity
  have lo : j < k := strict.lt_iff_lt.mp (by omega : (2 : ℕ)^j < 2^k)
  have high : (2 : ℕ)^k < 2^(j + 1) := by
    rw [pow_succ, Nat.mul_two]
    omega
  have hi : k < j + 1 := strict.lt_iff_lt.mp high
  omega

def Varied (xs : List ℕ) : Prop := ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b

private theorem nonunit_of_length_lt_sum (xs : List ℕ) (h : xs.length < xs.sum) :
    ∃ a ∈ xs, 1 < a := by
  by_contra! hsmall
  have bound (ys : List ℕ) (hall : ∀ a ∈ ys, a ≤ 1) : ys.sum ≤ ys.length := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hall a (by simp)
      have ht := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (not_le_of_gt h) (bound xs hsmall)

theorem initial_blocks (n : ℕ) (hn : 0 < n) (nonpower : ¬ Power n) :
    ∃ xs : List ℕ, (∀ a ∈ xs, Power a) ∧ xs.sum = n ∧ xs.length = weight n ∧ Varied xs := by
  let xs := expand (Nat.digits 2 n)
  have len : xs.length = weight n := expand_length _
  have sum : xs.sum = n := (expand_sum _).trans (Nat.ofDigits_digits _ _)
  have nd : xs.Nodup := expand_nodup _ fun a ha => by
    have h := Nat.digits_lt_base (by decide : 1 < 2) ha
    omega
  have wpos := weight_pos n hn
  have wneq : weight n ≠ 1 := fun h => nonpower ((power_iff_weight_one n).mpr h)
  have many : 2 ≤ xs.length := by omega
  refine ⟨xs, expand_power _, sum, len, ?_⟩
  match xs, many, nd with
  | a :: b :: ys, _, nd =>
      have hne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      exact ⟨a, by simp, b, by simp, hne⟩

/-- Split a splittable power, preserving a varied list before the all-ones stage. -/
theorem split_block (xs : List ℕ) (powers : ∀ a ∈ xs, Power a) (varied : Varied xs)
    (room : xs.length + 1 < xs.sum) :
    ∃ ys : List ℕ, (∀ a ∈ ys, Power a) ∧ ys.sum = xs.sum ∧
      ys.length = xs.length + 1 ∧ Varied ys := by
  obtain ⟨a, ha, big, policy⟩ : ∃ a ∈ xs, 1 < a ∧ (1 ∈ xs ∨ ∀ x ∈ xs, a ≤ x) := by
    by_cases unit : 1 ∈ xs
    · obtain ⟨x, hx, hbig⟩ := nonunit_of_length_lt_sum xs (by omega)
      exact ⟨x, hx, hbig, Or.inl unit⟩
    · have ne : xs.toFinset.Nonempty := by
        obtain ⟨x, hx, _⟩ := nonunit_of_length_lt_sum xs (by omega)
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      let x := xs.toFinset.min' ne
      have hx : x ∈ xs := List.mem_toFinset.mp (Finset.min'_mem _ _)
      have pos := power_pos (powers x hx)
      have notone : x ≠ 1 := fun e => unit (e ▸ hx)
      exact ⟨x, hx, by omega, Or.inr (fun y hy => Finset.min'_le _ _ (List.mem_toFinset.mpr hy))⟩
  obtain ⟨k, hk⟩ := powers a ha
  cases k with
  | zero => simp [hk] at big
  | succ k =>
      let b : ℕ := 2^k
      have aeq : a = b + b := by rw [hk, pow_succ, Nat.mul_two]
      have bPos : 0 < b := by dsimp [b]; positivity
      let rest := xs.erase a
      let ys := b :: b :: rest
      have reordered : xs.Perm (a :: rest) := List.perm_cons_erase ha
      have sameSum : ys.sum = xs.sum := by
        have h := reordered.sum_eq
        simp only [ys, List.sum_cons] at h ⊢
        omega
      have longer : ys.length = xs.length + 1 := by
        have h := reordered.length_eq
        simp only [ys, List.length_cons] at h ⊢
        omega
      refine ⟨ys, ?_, sameSum, longer, ?_⟩
      · intro x hx
        simp only [ys, List.mem_cons] at hx
        rcases hx with rfl | rfl | hr
        · exact ⟨k, rfl⟩
        · exact ⟨k, rfl⟩
        · exact powers x (List.mem_of_mem_erase hr)
      · rcases policy with one | smallest
        · have keep : 1 ∈ rest := (List.mem_erase_of_ne (by omega : 1 ≠ a)).2 one
          have one' : 1 ∈ ys := by simp [ys, keep]
          obtain ⟨x, hx, gt⟩ := nonunit_of_length_lt_sum ys (by omega)
          exact ⟨1, one', x, hx, by omega⟩
        · obtain ⟨x, hx, y, hy, diff⟩ := varied
          have other : ∃ z ∈ xs, z ≠ a := by
            by_cases eq : x = a
            · exact ⟨y, hy, fun h => diff (eq.trans h.symm)⟩
            · exact ⟨x, hx, eq⟩
          obtain ⟨z, hz, hne⟩ := other
          have keep : z ∈ rest := (List.mem_erase_of_ne hne).2 hz
          have large := smallest z hz
          exact ⟨b, by simp [ys], z, by simp [ys, keep], by omega⟩

theorem grow_blocks (xs : List ℕ) (powers : ∀ a ∈ xs, Power a) (varied : Varied xs)
    (k : ℕ) (lo : xs.length ≤ k) (hi : k < xs.sum) :
    ∃ ys : List ℕ, (∀ a ∈ ys, Power a) ∧ ys.sum = xs.sum ∧ ys.length = k ∧ Varied ys := by
  induction k with
  | zero =>
      exact ⟨xs, powers, rfl, Nat.eq_zero_of_le_zero lo, varied⟩
  | succ k ih =>
      by_cases eq : xs.length = k + 1
      · exact ⟨xs, powers, rfl, eq, varied⟩
      · obtain ⟨ys, p, sum, len, v⟩ := ih (by omega) (by omega)
        obtain ⟨zs, pz, sz, lz, vz⟩ := split_block ys p v (by omega)
        exact ⟨zs, pz, sz.trans sum, by omega, vz⟩

/-- Reorder a varied list so the first block is largest and the second is smaller. -/
theorem largest_first (xs : List ℕ) (varied : Varied xs) :
    ∃ a b : ℕ, ∃ rest : List ℕ, xs.Perm (a :: b :: rest) ∧ b < a ∧ ∀ x ∈ rest, x ≤ a := by
  obtain ⟨x, hx, y, hy, different⟩ := varied
  have nonempty : xs.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr hx⟩
  let a := xs.toFinset.max' nonempty
  have ha : a ∈ xs := List.mem_toFinset.mp (Finset.max'_mem _ _)
  have maxBound (z : ℕ) (hz : z ∈ xs) : z ≤ a :=
    Finset.le_max' _ _ (List.mem_toFinset.mpr hz)
  have lesser : ∃ z ∈ xs, z < a := by
    have xle := maxBound x hx
    have yle := maxBound y hy
    by_cases h : x < a
    · exact ⟨x, hx, h⟩
    · exact ⟨y, hy, by omega⟩
  obtain ⟨b, hb, less⟩ := lesser
  have keep : b ∈ xs.erase a := (List.mem_erase_of_ne (by omega : b ≠ a)).2 hb
  have moved : (xs.erase a).Perm (b :: (xs.erase a).erase b) := List.perm_cons_erase keep
  refine ⟨a, b, (xs.erase a).erase b, (List.perm_cons_erase ha).trans (moved.cons _), less, ?_⟩
  intro z hz
  exact maxBound z (List.mem_of_mem_erase (List.mem_of_mem_erase hz))

end SymmetrySpectrum
