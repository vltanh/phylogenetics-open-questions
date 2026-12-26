import EvenFive.AllSizes

/-! Even-pattern counts on binary hosts and their values on even trees. -/
namespace EvenFive

abbrev Row := ℕ → ℚ

def weight (k : ℕ) : ℚ := if k % 2 = 0 then 1/2 else 1

def mixed (k : ℕ) (p q : Row) : ℚ :=
  weight k * (p (k/2)*q ((k+1)/2) + p ((k+1)/2)*q (k/2))

def combine (p q : Row) : Row := fun k =>
  p k + q k + if 2 ≤ k then mixed k p q else 0

def singletonRow : Row := fun k => if k = 1 then 1 else 0

/-- Each coefficient counts leaf sets inducing the even pattern of that size. -/
def copies : RTree → Row
  | .leaf => singletonRow
  | .node l r => combine (copies l) (copies r)

def profile : ℕ → Row
  | 0 => fun _ => 0
  | 1 => singletonRow
  | n+2 => combine (profile ((n+2)/2)) (profile ((n+3)/2))
termination_by n => n
decreasing_by all_goals omega

def f (k n : ℕ) := profile n k

def h (k a b : ℕ) := mixed k (profile a) (profile b)

def OptimalSplit (k : ℕ) : Prop := ∀ a b : ℕ, combine (profile a) (profile b) k ≤ f k (a+b)

def load (k m : ℕ) : ℚ :=
  if k ≤ m then m * (1 - f k (m-1) / f k m) else k

def Ordered (k : ℕ) : Prop :=
  ∀ i j a b : ℕ, 1 ≤ i → i ≤ j → j ≤ k → a ≤ b → f i a * f j b ≥ f j a * f i b

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; split <;> norm_num

theorem combine_comm (p q : Row) : combine p q = combine q p := by
  funext k
  unfold combine mixed
  split <;> ring

theorem h_eq (k a b : ℕ) :
    h k a b = weight k * (f (k/2) a * f ((k+1)/2) b + f ((k+1)/2) a * f (k/2) b) := rfl

theorem h_comm (k a b : ℕ) : h k a b = h k b a := by rw [h_eq,h_eq]; ring

theorem h_even (i a b : ℕ) : h (2*i) a b = f i a * f i b := by
  rw [h_eq, show 2*i/2=i by omega,show (2*i+1)/2=i by omega]
  norm_num [weight]
  ring

theorem h_odd (i a b : ℕ) :
    h (2*i+1) a b = f i a * f (i+1) b + f (i+1) a * f i b := by
  rw [h_eq,show (2*i+1)/2=i by omega,show (2*i+1+1)/2=i+1 by omega]
  simp [weight]

theorem combine_apply {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    combine (profile a) (profile b) k = f k a + f k b + h k a b := by
  simp only [combine,ite_eq_left hk]; rfl

@[simp] theorem f_zero (k : ℕ) : f k 0 = 0 := by simp [f,profile]
@[simp] theorem f_leaf (k : ℕ) : f k 1 = if k=1 then 1 else 0 := by simp [f,profile,singletonRow]

theorem combine_zero (q : Row) : combine (profile 0) q = q := by
  funext k
  simp [combine,mixed,profile]

theorem profile_split (a b : ℕ) (ha : a ≤ b+1) (hb : b ≤ a+1) :
    profile (a+b) = combine (profile a) (profile b) := by
  by_cases hv : 2 ≤ a+b
  · obtain ⟨n,hn⟩ : ∃ n, a+b=n+2 := ⟨a+b-2,by omega⟩
    rw [hn, profile]
    by_cases h : a ≤ b
    · rw [show (n+2)/2=a by omega,show (n+3)/2=b by omega]
    · rw [show (n+2)/2=b by omega,show (n+3)/2=a by omega,combine_comm]
  rcases (show a=0 ∨ b=0 by omega) with rfl|rfl
  · simp [combine_zero]
  · rw [combine_comm,combine_zero,Nat.add_zero]

theorem f_split {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) (ha : a ≤ b+1) (hb : b ≤ a+1) :
    f k (a+b) = f k a + f k b + h k a b := by
  rw [← combine_apply hk, ← profile_split a b ha hb]; rfl

theorem f_one (n : ℕ) : f 1 n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 2
    · interval_cases n <;> simp
    let a := n/2
    let b := (n+1)/2
    have e : n=a+b := by unfold a b; omega
    have ep := profile_split a b (by unfold a b; omega) (by unfold a b; omega)
    have ea := ih a (by unfold a; omega)
    have eb := ih b (by unfold b; omega)
    rw [e]
    change profile (a+b) 1 = _
    rw [ep]
    simp only [combine,ite_eq_right (show ¬2≤(1:ℕ) by decide),add_zero,Nat.cast_add]
    exact congrArg₂ (· + ·) ea eb

theorem f_bounds {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ f k n ∧ (0 < f k n ↔ k ≤ n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h1 : k=1
    · subst k; simp [f_one]; omega
    by_cases hs : n<2
    · interval_cases n <;> simp [h1] <;> omega
    let a := n/2
    let b := (n+1)/2
    have ha : a<n := by unfold a; omega
    have hb : b<n := by unfold b; omega
    have e : n=a+b := by unfold a b; omega
    have en : f k n = f k a + f k b + weight k *
        (f (k/2) a * f ((k+1)/2) b + f ((k+1)/2) a * f (k/2) b) := by
      rw [e,f_split (by omega) _ _ (by unfold a b; omega) (by unfold a b; omega),h_eq]
    have ⟨u,up⟩ := ih a ha hk
    have ⟨v,vp⟩ := ih b hb hk
    have ⟨r,rp⟩ := ih a ha (show 1 ≤ k/2 by omega)
    have ⟨s,sp⟩ := ih b hb (show 1 ≤ (k+1)/2 by omega)
    have ⟨t,tp⟩ := ih a ha (show 1 ≤ (k+1)/2 by omega)
    have ⟨w,wp⟩ := ih b hb (show 1 ≤ k/2 by omega)
    have hw := weight_pos k
    rw [en]
    constructor
    · positivity
    by_cases hl : k ≤ n
    · have r0 := rp.mpr (by unfold a; omega)
      have s0 := sp.mpr (by unfold b; omega)
      exact iff_of_true (by positivity) hl
    · have z {q : ℚ} {p : Prop} (hu : 0 ≤ q) (hp : 0 < q ↔ p) (hh : ¬p) : q=0 :=
        le_antisymm (le_of_not_gt (mt hp.mp hh)) hu
      have zrs : f (k/2) a * f ((k+1)/2) b=0 := by
        rcases (show ¬ k/2≤a ∨ ¬ (k+1)/2≤b by omega) with hx|hx
        · rw [z r rp hx,zero_mul]
        · rw [z s sp hx,mul_zero]
      rw [z u up (by omega), z v vp (by omega),zrs,z t tp (by unfold a; omega)]
      simp [hl]

theorem f_nn {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : 0 ≤ f k n := (f_bounds hk n).1

theorem f_pos {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : 0 < f k n :=
  (f_bounds hk n).2.mpr hn

theorem f_small {k n : ℕ} (hn : n < k) : f k n = 0 := by
  have hz := f_bounds (show 1 ≤ k by omega) n
  exact le_antisymm (le_of_not_gt (mt hz.2.mp (by omega))) hz.1

theorem h_nn {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) : 0 ≤ h k a b := by
  rw [h_eq]
  have hu := weight_pos k
  have hi := f_nn (show 1 ≤ k/2 by omega)
  have hj := f_nn (show 1 ≤ (k+1)/2 by omega)
  exact mul_nonneg hu.le (add_nonneg (mul_nonneg (hi _) (hj _)) (mul_nonneg (hj _) (hi _)))

theorem OptimalSplit.bound {k : ℕ} (r : OptimalSplit k) (hk : 2 ≤ k) (a b : ℕ) :
    f k a + f k b + h k a b ≤ f k (a+b) := by rw [← combine_apply hk]; exact r a b

theorem OptimalSplit.mono {k : ℕ} (r : OptimalSplit k) (hk : 1 ≤ k) : Monotone (f k) := by
  intro a b ha
  by_cases he : k=1
  · simp [he, f_one, ha]
  have l := r.bound (by omega) a (b-a)
  rw [Nat.add_sub_of_le ha] at l
  exact le_trans (le_add_of_nonneg_right (f_nn hk (b-a)))
    ((le_add_of_nonneg_right (h_nn (by omega) a (b-a))).trans l)

theorem induct_split {P : ℕ → Prop} (z : P 0) (o : P 1)
    (step : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ a+1 → P a → P b → P (a+b)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n≤1
    · interval_cases n <;> assumption
    have e : n=n/2+(n+1)/2 := by omega
    exact e.symm ▸ step (n/2) ((n+1)/2) (by omega) (by omega) (by omega)
      (ih _ (by omega)) (ih _ (by omega))

theorem f_two (n : ℕ) : f 2 n = c2 n := by
  refine induct_split (P:=fun i => f 2 i = c2 i) (by norm_num [c2]) (by norm_num [c2]) ?_ n
  intro a b _ he hl ia ib
  rw [f_split (by decide) _ _ (by omega) hl,ia,ib,h_even 1, f_one, f_one]
  simp only [c2,Nat.cast_add]
  ring

theorem f_three (n : ℕ) : f 3 n = c3 n := by
  refine induct_split (P:=fun i => f 3 i = c3 i) (by norm_num [c3]) (by norm_num [c3]) ?_ n
  intro a b _ he hl ia ib
  rw [f_split (by decide) _ _ (by omega) hl,ia,ib,h_odd 1, f_one, f_one, f_two,f_two]
  simp only [c2,c3,Nat.cast_add]
  ring

theorem small_split {k : ℕ} (hp : 1 ≤ k) (hs : k ≤ 3) : OptimalSplit k := by
  intro a b
  interval_cases k
  · simp only [combine,ite_eq_right (show ¬2≤(1:ℕ) by decide),add_zero]
    change f 1 a + f 1 b ≤ f 1 (a+b)
    simp [f_one]
  · rw [combine_apply (by decide),h_even 1,f_one,f_one,f_two,f_two,f_two]
    simp only [c2,Nat.cast_add]
    exact le_of_eq (by ring)
  · rw [combine_apply (by decide),h_odd 1,f_one,f_one,f_two,f_two,f_three,f_three,f_three]
    simp only [c2,c3,Nat.cast_add]
    exact le_of_eq (by ring)

end EvenFive
