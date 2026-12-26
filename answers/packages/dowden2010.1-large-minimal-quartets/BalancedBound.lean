import Std

namespace LargeMinimalQuartets.Balanced

/-- Unordered pairs of n labels. This version needs only Lean's standard library. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

theorem twice_pairs (n : Nat) : 2 * pairs n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs,Nat.mul_add,Nat.succ_mul,Nat.mul_succ]
    omega

theorem pairs_add (a b : Nat) : pairs (a+b) = pairs a + pairs b + a*b := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    change pairs (a+b) + (a+b) = pairs a + (pairs b + b) + a*(b+1)
    rw [ih,Nat.mul_succ]
    omega

theorem composition_deficit {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    pairs (a+b) = pairs a + pairs b + (a-1)*(b-1) + (a+b-1) := by
  cases a <;> cases b <;> first | omega | skip
  rw [pairs_add]
  simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one]
  omega

/-- The numerical induction is stated for a predicate, so its conclusion retains
an actual realizing system as well as a lower bound on its cardinality. -/
theorem bound_at_height (R : Nat → Nat → Prop)
    (base : ∀ n, 3 ≤ n → n ≤ 5 → R n (n-3))
    (join : ∀ a b x y, 3 ≤ a → 3 ≤ b → R a x → R b y →
      R (a+b) (x+y+(a-1)*(b-1))) (h n : Nat) (hn : 3 ≤ n) (size : n ≤ 2^h) :
    ∃ q, R n q ∧ pairs n ≤ q + n*(h+2) := by
  induction h generalizing n with
  | zero => simp at size; omega
  | succ h ih =>
    by_cases small : n ≤ 5
    · refine ⟨_,base n hn small,?_⟩
      have hv : n=3 ∨ n=4 ∨ n=5 := by omega
      rcases hv with rfl | rfl | rfl <;> simp [pairs,Nat.mul_add] <;> omega
    · let a := n/2
      let b := n-a
      have sum : a+b=n := by dsimp [a,b]; omega
      have a3 : 3 ≤ a := by dsimp [a]; omega
      have b3 : 3 ≤ b := by dsimp [b,a]; omega
      rw [Nat.pow_succ] at size
      have ah : a ≤ 2^h := by dsimp [a]; omega
      have bh : b ≤ 2^h := by dsimp [a,b]; omega
      obtain ⟨x,hx,lx⟩ := ih a a3 ah
      obtain ⟨y,hy,ly⟩ := ih b b3 bh
      rw [← sum]
      refine ⟨_,join a b x y a3 b3 hx hy,?_⟩
      rw [composition_deficit (by omega) (by omega)]
      have eq : (a+b)*(h+1+2) = a*(h+2) + b*(h+2) + (a+b) := by
        rw [show h+1+2=h+2+1 by omega,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega

theorem bound_all_orders (R : Nat → Nat → Prop)
    (base : ∀ n, 3 ≤ n → n ≤ 5 → R n (n-3))
    (join : ∀ a b x y, 3 ≤ a → 3 ≤ b → R a x → R b y →
      R (a+b) (x+y+(a-1)*(b-1))) (n : Nat) (hn : 3 ≤ n) :
    ∃ q, R n q ∧ pairs n ≤ q + n*(n.log2+3) := by
  apply bound_at_height R base join (n.log2+1) n hn
  exact Nat.le_of_lt ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))

/-- For an equal binary recursion starting at four leaves the deficit is exact. -/
theorem dyadic_orders (R : Nat → Nat → Prop) (base : R 4 1)
    (join : ∀ a b x y, 3 ≤ a → 3 ≤ b → R a x → R b y →
      R (a+b) (x+y+(a-1)*(b-1))) (h : Nat) :
    ∃ q, R (2^(h+2)) q ∧ pairs (2^(h+2)) = q + (h+1)*2^(h+2) + 1 := by
  induction h with
  | zero => exact ⟨1,base,rfl⟩
  | succ h ih =>
    let n := 2^(h+2)
    have n3 : 3 ≤ n := by
      dsimp [n]; rw [Nat.pow_succ,Nat.pow_succ]
      have : 0 < 2^h := Nat.pow_pos (by decide)
      omega
    have next : 2^(h+1+2) = n+n := by
      change 2^((h+2)+1) = _
      rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨q,hq,deficit⟩ := ih
    change pairs n = q + (h+1)*n + 1 at deficit
    rw [next]
    refine ⟨_,join n n q q n3 n3 hq hq,?_⟩
    rw [composition_deficit (by omega) (by omega),Nat.mul_add,Nat.succ_mul]
    omega

/-- Exact balanced count throughout a dyadic interval, including both boundaries.
The shifted deficit is affine on that interval. -/
theorem exact_at_height (R : Nat → Nat → Prop)
    (base : ∀ n, 3 ≤ n → n ≤ 5 → R n (n-3))
    (join : ∀ a b x y, 3 ≤ a → 3 ≤ b → R a x → R b y →
      R (a+b) (x+y+(a-1)*(b-1))) (h n : Nat) (hn : 3 ≤ n)
    (low : 2^h ≤ n) (high : n ≤ 2^(h+1)) :
    ∃ q, R n q ∧ pairs n + 2^(h+1) = q + (h+1)*n + 1 := by
  induction h generalizing n with
  | zero => simp at high; omega
  | succ h ih =>
    by_cases small : n ≤ 5
    · refine ⟨_,base n hn small,?_⟩
      have hh : h < 2 := by
        by_cases neg : 2 ≤ h
        · have hp : 2^3 ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · omega
      have vals : n=3 ∨ n=4 ∨ n=5 := by omega
      have hs : h=0 ∨ h=1 := by omega
      rcases hs with rfl | rfl <;> rcases vals with rfl | rfl | rfl <;> first | rfl | omega
    · let a := n/2
      let b := n-a
      have sum : a+b=n := by dsimp [a,b]; omega
      have a3 : 3 ≤ a := by dsimp [a]; omega
      have b3 : 3 ≤ b := by dsimp [a,b]; omega
      have lower : 2^h * 2 ≤ n := by simpa [Nat.pow_succ] using low
      have upper : n ≤ 2^(h+1) * 2 := by rwa [← Nat.pow_succ]
      obtain ⟨x,hx,ex⟩ := ih a a3 (by dsimp [a]; omega) (by dsimp [a]; omega)
      obtain ⟨y,hy,ey⟩ := ih b b3 (by dsimp [b,a]; omega) (by dsimp [b,a]; omega)
      rw [← sum]
      refine ⟨_,join a b x y a3 b3 hx hy,?_⟩
      rw [composition_deficit (by omega) (by omega),Nat.pow_succ 2 (h+1),
        Nat.succ_mul (h+1),Nat.mul_add]
      omega

theorem exact_all_orders (R : Nat → Nat → Prop)
    (base : ∀ n, 3 ≤ n → n ≤ 5 → R n (n-3))
    (join : ∀ a b x y, 3 ≤ a → 3 ≤ b → R a x → R b y →
      R (a+b) (x+y+(a-1)*(b-1))) (n : Nat) (hn : 3 ≤ n) :
    ∃ q, R n q ∧ pairs n + 2^(n.log2+1) = q + (n.log2+1)*n + 1 :=
  exact_at_height R base join n.log2 n hn (Nat.log2_self_le (by omega))
    (Nat.le_of_lt Nat.lt_log2_self)

end LargeMinimalQuartets.Balanced
