import EvenFive.SmallPatterns

/-! Crossing copies separate the relative first differences at consecutive pattern sizes. -/
namespace EvenFive

def rate (i x : ℕ) : ℚ :=
  if (i=3 ∧ 6 ≤ x) ∨ i=4 then 1/2 else 1/(i:ℚ)

def Spacing (K x : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i+1 ≤ K → i+1 ≤ x → rate i x ≤ load (i+1) x - load i x

theorem small_spacing {K x k : ℕ} (S : Through K) (hp : 1 ≤ k) (hs : k ≤ 5)
    (hu : k+1 ≤ K) (hx : k+1 ≤ x) : rate k x ≤ load (k+1) x - load k x := by
  interval_cases k
  · rw [load_one (by omega),load_two (by omega)]
    norm_num [rate]
  · rw [load_two (by omega),load_three (by omega)]
    norm_num [rate]
  · have h := load_four S hu x
    rw [load_three (by omega)]
    by_cases hx' : 6 ≤ x
    · norm_num [rate,hx']; linarith only [h.2 hx']
    · norm_num [rate,hx']; linarith only [h.1]
  · have g := (load_bound S (by decide : 1 ≤ 4) (by omega) x).2
    norm_num [rate] at g ⊢
    linarith only [g,load_five S hu x]
  · have g := (load_bound S (by decide : 1 ≤ 5) (by omega) x).2
    norm_num [rate] at g ⊢
    linarith only [g,load_six S hu x]

theorem rate_range {i x : ℕ} (hi : 3 ≤ i) : 0 < rate i x ∧ rate i x ≤ 1/2 := by
  unfold rate
  split
  · norm_num
  · have hl : (3:ℚ) ≤ i := by exact_mod_cast hi
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem rate_pos {i x : ℕ} (hi : 1 ≤ i) : 0 < rate i x := by
  unfold rate; split <;> positivity

theorem Spacing.mono {K x : ℕ} (h : Spacing K x) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ K) (hx : b ≤ x) : load a x ≤ load b x := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b he ih =>
    have hv := h b (by omega) hb hx
    exact le_trans (ih (by omega) (by omega))
      (by linarith only [hv,rate_pos (x:=x) (show 1≤b by omega)])

private theorem step_bounds {p q X g : ℚ} (hp : 0 < g) (hg : g ≤ 1/2)
    (h : g ≤ q-p) (he : 0 ≤ X-q) :
    g/2 ≤ meanStep p q X - p ∧ 0 ≤ q-meanStep p q X ∧
    (1 ≤ X-q → 2/5*g ≤ q-meanStep p q X) ∧
      (3 ≤ X-q → 6/13*g ≤ q-meanStep p q X) := by
  have hd : 0 < 2*X-p-q := by linarith
  have hq : q-meanStep p q X = (q-p)*(X-q)/(2*X-p-q) := by
    unfold meanStep
    rw [←sub_sub, sub_eq_iff_eq_add, ←add_div, eq_div_iff hd.ne']
    ring
  rw [hq]
  refine ⟨?_,?_,?_,?_⟩
  · unfold meanStep
    rw [add_sub_cancel_left,le_div_iff₀ hd]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hd.le,sq_nonneg (q-p)]
  · exact div_nonneg (mul_nonneg (hp.le.trans h) he) hd.le
  · intro hw
    rw [le_div_iff₀ hd]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤X-q-2/5*g by linarith),
      mul_nonneg hp.le (show 0≤X-q-2*g by linarith)]
  · intro hu
    rw [le_div_iff₀ hd]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤X-q-6/13*g by linarith),
      mul_nonneg hp.le (show 0≤X-q-6*g by linarith)]

theorem center_bounds {K k x y : ℕ} (S : Through K) (old : Spacing K x)
    (hk : 6 ≤ k) (hu : k ≤ K) (hn : k ≤ x+y) (hy : y ≤ x) :
    load (k/2) x ≤ center k x y ∧ center k x y ≤ load ((k+1)/2) x := by
  unfold center
  split
  · next h => rw [show (k+1)/2=k/2 by omega]; simp
  next h =>
    let i := k/2
    have hp : 3 ≤ i := by unfold i; omega
    have ej : (k+1)/2=i+1 := by unfold i; omega
    have he := old i (by omega) (by omega) (by omega)
    have hr := rate_range (x:=x) hp
    rw [ej]
    change load i x ≤ _ ∧ _ ≤ load (i+1) x
    split
    · change load i x ≤ (load i x+load (i+1) x)/2 ∧ _ ≤ _
      constructor <;> unfold i at * <;> linarith [hr.1]
    next ne =>
      have up := (load_bound S (show 1 ≤ i+1 by omega) (by omega) x).2
      have u : ((i+1:ℕ):ℚ) ≤ x := by exact_mod_cast (show i+1≤x by omega)
      have hs := step_bounds (X:=x) hr.1 hr.2 he (by linarith)
      change load i x ≤ meanStep (load i x) (load (i+1) x) x ∧
        meanStep (load i x) (load (i+1) x) x ≤ load (i+1) x
      constructor <;> linarith only [hs.1,hs.2.1,hr.1]

def factor (k x : ℕ) : ℚ := if x<k then 2/3 else if k=6 then 11/12 else 4/5

theorem central_gap {K k x y : ℕ} (S : Through K) (old : Spacing K x)
    (hk : 6 ≤ k) (hu : k+1 ≤ K) (hn : k+1 ≤ x+y) (hy : y ≤ x) (hx : x ≤ y+1) :
    factor k x * rate (k/2) x ≤ scale x y * (center (k+1) x y - center k x y) := by
  let i := k/2
  have hp : 3 ≤ i := by unfold i; omega
  have hh : 2*i=k ∨ 2*i+1=k := by unfold i; omega
  have he := old i (by omega) (by omega) (by omega)
  have hr := rate_range (x:=x) hp
  have h0 := (scale_range (by omega) hy).1
  have high : factor k x ≤ scale x y / 2 := by
    unfold factor
    split
    · have e := scale_min hx hy (by decide : 1≤4) (by omega)
      norm_num at e; linarith
    next h =>
      have e := scale_min hx hy (by decide : 1≤6) (by omega)
      norm_num at e; split <;> linarith
  have base (z : ℚ) (hz : rate i x/2 ≤ z) : factor k x * rate i x ≤ scale x y * z := by
    linarith only [mul_le_mul_of_nonneg_right high hr.1.le,mul_le_mul_of_nonneg_left hz h0]
  change factor k x * rate i x ≤ _
  by_cases eq : x=y
  · rcases hh with ee|ee
    · rw [←ee,center_even,center_odd,ite_eq_left eq]
      rw [←ee] at base
      apply base; linarith only [he]
    · rw [←ee,show 2*i+1+1=2*(i+1) by omega,center_even,center_odd,ite_eq_left eq]
      rw [←ee] at base
      apply base; linarith only [he]
  have up := (load_bound S (show 1 ≤ i+1 by omega) (by omega) x).2
  have u : ((i+1:ℕ):ℚ) ≤ x := by exact_mod_cast (show i+1≤x by omega)
  have hs := step_bounds (X:=x) hr.1 hr.2 he (by linarith)
  rcases hh with ee|ee
  · rw [←ee,center_even,center_odd,ite_eq_right eq]
    rw [←ee] at base
    exact base _ hs.1
  rw [show k+1=2*(i+1) by omega,center_even,←ee,center_odd,ite_eq_right eq]
  by_cases sm : x<2*i+1
  · simp only [factor,ite_eq_left sm]
    have e := scale_min hx hy (by decide : 1≤4) (by omega)
    norm_num at e
    have more : ((i+1:ℕ):ℚ)+1 ≤ x := by exact_mod_cast (show i+1+1≤x by omega)
    have t := hs.2.2.1 (by linarith)
    linarith only [mul_le_mul_of_nonneg_left t h0,mul_le_mul_of_nonneg_right e hr.1.le,hr.1]
  have ee' : 2*i+1≠6 := by omega
  simp only [factor,ite_eq_right sm,ite_eq_right ee']
  have e := scale_min hx hy (by decide : 1≤7) (by omega)
  norm_num at e
  have u' : ((i+1:ℕ):ℚ)+3 ≤ x := by exact_mod_cast (show i+1+3≤x by omega)
  have out := hs.2.2.2 (by linarith)
  linarith only [mul_le_mul_of_nonneg_left out h0,mul_le_mul_of_nonneg_right e hr.1.le,hr.1]

end EvenFive
