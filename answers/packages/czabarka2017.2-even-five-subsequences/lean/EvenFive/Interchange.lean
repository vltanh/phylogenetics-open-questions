import EvenFive.Profile

/-! Pair the smaller left grandchild with the larger right grandchild. Each cross term splits into a linear and a quadratic comparison. -/
namespace EvenFive

private def linearPart (g : ℕ → ℚ) (w : ℕ → ℕ → ℚ) (a b c d : ℕ) :=
  (g a + g d)*w c b + (g b + g c)*w a d - (g a + g b)*w c d - (g c + g d)*w a b

private theorem linear_pair (a b c d : ℕ) (g u v : ℕ → ℚ)
    (hu : u a ≤ u c) (hv : v b ≤ v d)
    (hgu : u a * g c ≥ g a * u c) (hgv : v b * g d ≥ g b * v d) :
    0 ≤ linearPart g (fun x y => u x * v y) a b c d := by
  unfold linearPart
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hgu),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hgv)]

private theorem linear_ok {M i j a b c d : ℕ}
    (hm : Ordered M) (mo : ∀ p, 1 ≤ p → p ≤ M → Monotone (f p))
    (hi : i ≤ M) (hj : 2 ≤ j) (hs : (j+1)/2 ≤ i) (ha : a ≤ c) (hb : b ≤ d) :
    0 ≤ linearPart (f i) (h j) a b c d := by
  have he (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) (lu : u ≤ i) (lv : v ≤ i) :=
    linear_pair a b c d (f i) (f u) (f v)
      (mo u hu (lu.trans hi) ha) (mo v hv (lv.trans hi) hb)
      (hm u i a c hu lu hi ha) (hm v i b d hv lv hi hb)
  have hp := mul_nonneg (weight_pos j).le
    (add_nonneg (he (j/2) ((j+1)/2) (by omega) (by omega) (by omega) hs)
      (he ((j+1)/2) (j/2) (by omega) (by omega) hs (by omega)))
  unfold linearPart at *
  simp only [h_eq]
  linarith only [hp]

private theorem square_part {M i a b c d : ℕ}
    (hm : Ordered M) (hi : 2 ≤ i) (hl : i ≤ M) (ha : a ≤ c) (hb : b ≤ d) :
    0 ≤ h i a d*h i b c + h i a d*h i b c - h i a b*h i c d - h i a b*h i c d := by
  obtain ⟨p,hp⟩ : ∃ p, i=2*p ∨ i=2*p+1 := ⟨i/2,by omega⟩
  rcases hp with rfl|rfl
  · simp only [h_even]
    exact le_of_eq (by ring)
  · simp only [h_odd]
    have e {x y} (hx : x ≤ y) :=
      sub_nonneg.mpr (hm p (p+1) x y (by omega) (by omega) (by omega) hx)
    linarith only [mul_nonneg (e ha) (e hb)]

private theorem rectangular_part {i : ℕ} (a b c d : ℕ) (_hi : 2 ≤ i) :
    0 ≤ h i a d*h (i+1) b c + h (i+1) a d*h i b c -
      h i a b*h (i+1) c d - h (i+1) a b*h i c d := by
  obtain ⟨p,hp⟩ : ∃ p, i=2*p ∨ i=2*p+1 := ⟨i/2,by omega⟩
  rcases hp with rfl|rfl
  · simp only [h_even,h_odd]
    exact le_of_eq (by ring)
  · rw [show 2*p+1+1=2*(p+1) by omega]
    simp only [h_even,h_odd]
    exact le_of_eq (by ring)

private def expansion (i a b : ℕ) := f i a + f i b + h i a b

private theorem expansion_ok {i : ℕ} (hi : 2 ≤ i) (s : OptimalSplit i) (a b : ℕ) :
    0 ≤ expansion i a b ∧ expansion i a b ≤ f i (a+b) :=
  ⟨add_nonneg (add_nonneg (f_nn (by omega) _) (f_nn (by omega) _)) (h_nn hi _ _),s.bound hi a b⟩

private theorem interchange_aux {k i j a b c d : ℕ}
    (ei : k/2=i) (ej : (k+1)/2=j) (hk : 4 ≤ k)
    (s : ∀ p, 1 ≤ p → p ≤ j → OptimalSplit p) (hm : Ordered j)
    (ha : a ≤ c) (hb : b ≤ d) (ha' : a ≤ b) (hb' : b ≤ a+1)
    (hc' : c ≤ d) (hd' : d ≤ c+1) :
    h k (a+b) (c+d) + h k a b + h k c d ≤ h k (a+d) (b+c) + h k a d + h k b c := by
  have mo (p : ℕ) (l : 1 ≤ p) (u : p ≤ j) := (s p l u).mono l
  have L := linear_ok (i:=i) (j:=j) hm mo (by omega) (by omega) (by omega) ha hb
  have R := linear_ok (i:=j) (j:=i) hm mo (by omega) (by omega) (by omega) ha hb
  have Q : 0 ≤ h i a d*h j b c + h j a d*h i b c -
      h i a b*h j c d - h j a b*h i c d := by
    rcases (show j=i ∨ j=i+1 by omega) with e|e
    · rw [e]
      exact square_part hm (by omega) (by omega) ha hb
    · rw [e]; exact rectangular_part a b c d (by omega)
  have prodle {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (lp : p ≤ j) (lq : q ≤ j) :
      expansion p a d * expansion q b c ≤ f p (a+d) * f q (b+c) := by
    have u := expansion_ok hp (s p (by omega) lp) a d
    have v := expansion_ok hq (s q (by omega) lq) b c
    exact mul_le_mul u.2 v.2 v.1 (u.1.trans u.2)
  have H := add_le_add (prodle (p:=i) (q:=j) (by omega) (by omega) (by omega) (by omega))
    (prodle (p:=j) (q:=i) (by omega) (by omega) (by omega) (by omega))
  have eq (p : ℕ) (hp : 2 ≤ p) : f p (a+b) = expansion p a b ∧ f p (c+d) = expansion p c d :=
    ⟨f_split hp _ _ (by omega) hb',f_split hp _ _ (by omega) hd'⟩
  obtain ⟨iab,icd⟩ := eq i (by omega)
  obtain ⟨jab,jcd⟩ := eq j (by omega)
  simp only [h_eq k,ei,ej,iab,icd,jab,jcd]
  unfold linearPart at L R
  rw [h_comm j c b] at L
  rw [h_comm i c b] at R
  unfold expansion at *
  have T := mul_nonneg (weight_pos k).le
    (add_nonneg (add_nonneg (add_nonneg L R) Q) (sub_nonneg.mpr H))
  linarith only [T]

theorem optimal_of_ordered {k : ℕ} (hk : 4 ≤ k)
    (s : ∀ p, 1 ≤ p → p ≤ (k+1)/2 → OptimalSplit p)
    (hm : Ordered ((k+1)/2)) : OptimalSplit k := by
  have ht : 2 ≤ k := by omega
  suffices z : ∀ n x y : ℕ, x+y=n → f k x + f k y + h k x y ≤ f k n by
    intro a b
    rw [combine_apply ht]
    exact z _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    suffices z : ∀ x y : ℕ, x ≤ y → x+y=n → f k x + f k y + h k x y ≤ f k n by
      intro x y he
      rcases le_total x y with l|l
      · exact z x y l he
      · rw [add_comm (f k x), h_comm]
        exact z y x l (by omega)
    intro x y lexy e
    by_cases hx : x=0
    · subst x
      rw [← combine_apply ht, combine_zero,show n=y by omega]; exact le_rfl
    by_cases hb : y ≤ x+1
    · exact (f_split ht x y (by omega) hb).symm.le.trans (by rw [e])
    let a := x/2
    let b := (x+1)/2
    let c := y/2
    let d := (y+1)/2
    have ex : x=a+b := by unfold a b; omega
    have ey : y=c+d := by unfold c d; omega
    have ab : a ≤ b := by unfold a b; omega
    have ab' : b ≤ a+1 := by unfold a b; omega
    have cd : c ≤ d := by unfold c d; omega
    have cd' : d ≤ c+1 := by unfold c d; omega
    have g := interchange_aux (k:=k) (i:=k/2) (j:=(k+1)/2) rfl rfl hk s hm
      (show a ≤ c by omega) (show b ≤ d by omega) ab ab' cd cd'
    have u := ih (a+d) (by omega) a d rfl
    have v := ih (b+c) (by omega) b c rfl
    rw [ex,ey,f_split ht a b (by omega) ab',f_split ht c d (by omega) cd',
      show n=(a+d)+(b+c) by omega, f_split ht (a+d) (b+c) (by omega) (by omega)]
    linarith only [g,u,v]

end EvenFive
