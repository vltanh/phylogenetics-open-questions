import EvenFive.Profile

/-! Deleting a leaf on either side of a split and doubling both sides give bounds on the first difference and the mass below the root. -/
namespace EvenFive

def Through (K : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ K → OptimalSplit k

def DeleteBound (k n : ℕ) :=
  ((n : ℚ)-k)*f k n ≤ n*f k (n-1)

private theorem delete_product {a b i j k : ℕ}
    (p : DeleteBound i a) (q : DeleteBound j b) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : i+j=k) :
    ((a : ℚ)+b-k)*(f i a*f j b) ≤ a*(f i (a-1)*f j b)+b*(f i a*f j (b-1)) := by
  unfold DeleteBound at *
  rw [←he, Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right p (f_nn hj b),mul_le_mul_of_nonneg_left q (f_nn hi a)]

theorem deletion_bound {K : ℕ} (S : Through K) (n : ℕ) :
    ∀ k, 1 ≤ k → k ≤ K → DeleteBound k n := by
  refine induct_split (P:=fun m => ∀ k, 1 ≤ k → k ≤ K → DeleteBound k m) ?_ ?_ ?_ n
  · intro k _ _; simp [DeleteBound]
  · intro k _ _; by_cases h : k=1 <;> simp [DeleteBound,h]
  intro a b ha hab hb u v k hk hK
  by_cases he : k=1
  · subst k
    simp only [DeleteBound,f_one,Nat.cast_sub (show 1≤a+b by omega),Nat.cast_one]
    exact le_of_eq (by ring)
  have hl : 2 ≤ k := by omega
  have cp : ((a : ℚ)+b-k)*h k a b ≤ a*h k (a-1) b+b*h k a (b-1) := by
    have e (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=k) :=
      delete_product (u i hi (by omega)) (v j hj (by omega)) hi hj hij
    have g := mul_le_mul_of_nonneg_left
      (add_le_add (e (k/2) ((k+1)/2) (by omega) (by omega) (by omega))
        (e ((k+1)/2) (k/2) (by omega) (by omega) (by omega))) (weight_pos k).le
    simp only [h_eq]
    linarith only [g]
  have x := (S k hk hK).bound hl (a-1) b
  have y := (S k hk hK).bound hl a (b-1)
  rw [show a-1+b=a+b-1 by omega] at x
  rw [show a+(b-1)=a+b-1 by omega] at y
  have ua := u k hk hK
  have vb := v k hk hK
  unfold DeleteBound at *
  rw [f_split hl a b (by omega) hb,Nat.cast_add]
  linarith only [ua,vb,cp,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℚ) a),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℚ) b)]

def Twice (k n t : ℕ) :=
  (2 : ℚ)^k * (f k n + f k t) ≤ 2*f k (n+t)

private theorem twice_product {i j k a b t : ℕ}
    (p : Twice i a a) (q : Twice j b t) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (he : i+j=k) :
    (2:ℚ)^k * (f i a*f j b + f i a*f j t) ≤ 2*(f i (a+a)*f j (b+t)) := by
  unfold Twice at *
  have g := mul_le_mul (show (2:ℚ)^i*f i a ≤ f i (a+a) by linarith only [p])
    q (by have := f_nn hj b; have := f_nn hj t; positivity) (f_nn hi _)
  rw [←he,pow_add]
  linarith only [g]

theorem doubling {K : ℕ} (S : Through K) (n : ℕ) :
    ∀ t k, t ≤ n → n ≤ t+1 → 1 ≤ k → k ≤ K → Twice k n t := by
  refine induct_split (P:=fun m => ∀ t k, t ≤ m → m ≤ t+1 →
    1 ≤ k → k ≤ K → Twice k m t) ?_ ?_ ?_ n
  · intro t k ht _ _ _; have : t=0 := by omega
    simp [Twice,this]
  · intro t k ht _ _ _
    by_cases h1 : k=1
    · subst k; simp [Twice,f_one]
    interval_cases t
    · simp [Twice,h1]
    · have : 0 ≤ f k (1+1) := f_nn (by omega) _
      unfold Twice
      rw [f_leaf, ite_eq_right h1, add_zero, mul_zero]
      positivity
  intro a b ha hab hb u v t k ht ht' hk hK
  by_cases he : k=1
  · subst k; simp [Twice,f_one]
  have hl : 2 ≤ k := by omega
  let z := t-a
  have et : t=a+z := by unfold z; omega
  have hz : z ≤ b := by omega
  have hz' : b ≤ z+1 := by omega
  have cp : (2:ℚ)^k*(h k a b + h k a z) ≤ 2*h k (a+a) (b+z) := by
    have e (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i+j=k) :=
      twice_product (u a i le_rfl (by omega) hi (by omega)) (v z j hz hz' hj (by omega)) hi hj hij
    have g := mul_le_mul_of_nonneg_left
      (add_le_add (e (k/2) ((k+1)/2) (by omega) (by omega) (by omega))
        (e ((k+1)/2) (k/2) (by omega) (by omega) (by omega))) (weight_pos k).le
    simp only [h_eq]
    linarith only [g]
  have w := (S k hk hK).bound hl (a+a) (b+z)
  have ua := u a k le_rfl (by omega) hk hK
  have vb := v z k hz hz' hk hK
  unfold Twice at *
  rw [et,show a+b+(a+z)=a+a+(b+z) by omega, f_split hl a b (by omega) hb,
    f_split hl a z (by omega) (by omega)]
  linarith only [w,cp,ua,vb]

end EvenFive
