import PosteriorAmalgamation.Defs

noncomputable section
open scoped BigOperators
namespace PosteriorAmalgamation

@[simp] theorem entropyTerm_self (p : ℝ) : entropyTerm p p = 0 := by
  by_cases h : p = 0 <;> simp [entropyTerm, h]

@[simp] theorem entropy_self {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : entropy p p = 0 := by
  simp [entropy]

/-- On normalized vectors the generalized divergence is the usual forward KL. -/
theorem entropy_eq_KL {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : Probability p) (hq : Probability q) :
    entropy p q = ∑ x, p x * (Real.log (p x) - Real.log (q x)) := by
  have ht : ∀ u v : ℝ, entropyTerm u v = u*(Real.log u-Real.log v)-u+v := by
    intro u v
    by_cases h : u = 0 <;> simp [entropyTerm, h]
  simp only [entropy, ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2]
  ring

/-- Gibbs' inequality, including zero entries; support domination is explicit. -/
theorem entropyTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) : 0 ≤ entropyTerm p q := by
  by_cases hz : p = 0
  · simpa [entropyTerm, hz] using hq
  · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
    have hqq : 0 < q := hs hpp
    have h := Real.log_le_sub_one_of_pos (div_pos hqq hpp)
    rw [Real.log_div (ne_of_gt hqq) hz] at h
    have hm := mul_le_mul_of_nonneg_left h hp
    have he : p * (q / p - 1) = q - p := by field_simp
    rw [he] at hm
    simp only [entropyTerm, if_neg hz]
    linarith

theorem entropyTerm_zero_iff {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) : entropyTerm p q = 0 ↔ p = q := by
  constructor
  · intro he
    by_cases hz : p = 0
    · simpa [entropyTerm, hz] using he.symm
    · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
      have hqq : 0 < q := hs hpp
      by_contra hne
      have hr : q / p ≠ 1 := by
        intro hr
        have : q = p := (div_eq_one_iff_eq hz).mp hr
        exact hne this.symm
      have h := Real.log_lt_sub_one_of_pos (div_pos hqq hpp) hr
      rw [Real.log_div (ne_of_gt hqq) hz] at h
      have hm := mul_lt_mul_of_pos_left h hpp
      have hx : p * (q / p - 1) = q - p := by field_simp
      rw [hx] at hm
      simp only [entropyTerm, if_neg hz] at he
      linarith
  · intro h; subst q; exact entropyTerm_self p

theorem entropy_nonneg {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hs : Dominates q p) :
    0 ≤ entropy p q := by
  exact Finset.sum_nonneg fun x _ => entropyTerm_nonneg (hp x) (hq x) (hs x)

theorem entropy_zero_iff {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hs : Dominates q p) :
    entropy p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x (_ : x ∈ Finset.univ) => entropyTerm_nonneg (hp x) (hq x) (hs x))).mp h
    funext x
    exact (entropyTerm_zero_iff (hp x) (hq x) (hs x)).mp (hz x (Finset.mem_univ x))
  · intro h; subst q; exact entropy_self p

private theorem term_product {p r a b : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpr : 0 < p → 0 < r) (hab : 0 < p → 0 < a → 0 < b) :
    entropyTerm (p*a) (r*b) = a * entropyTerm p r + p * entropyTerm a b +
      (r-p)*(b-a) := by
  by_cases hp0 : p = 0
  · simp [entropyTerm, hp0]; ring
  by_cases ha0 : a = 0
  · simp [entropyTerm, ha0]; ring
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have haa : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hrr := hpr hpp
  have hbb := hab hpp haa
  simp [entropyTerm, hp0, ha0, mul_ne_zero hp0 ha0,
    Real.log_mul hp0 ha0, Real.log_mul (ne_of_gt hrr) (ne_of_gt hbb)]
  <;> ring

/-- KL chain rule with arbitrary conditional distributions at zero-mass cores. -/
theorem entropy_chain {A : Type*} [Fintype A] {p r : ℝ} {a b : A → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (ha : Probability a) (hb : Probability b)
    (hpr : 0 < p → 0 < r) (hab : 0 < p → Dominates b a) :
    (∑ x, entropyTerm (p * a x) (r * b x)) = entropyTerm p r + p * entropy a b := by
  calc
    _ = ∑ x, (a x * entropyTerm p r + p * entropyTerm (a x) (b x) +
        (r-p)*(b x-a x)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact term_product hp hr (ha.1 x) (hb.1 x) hpr (fun h => hab h x)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, ha.2, hb.2, entropy]
      ring

theorem barycenter_nonneg {I S : Type*} [Fintype I]
    {w : I → ℝ} {p : I → S → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i s, 0 ≤ p i s) (s : S) : 0 ≤ barycenter w p s := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hp i s)

theorem barycenter_positive {I S : Type*} [Fintype I]
    {w : I → ℝ} {p : I → S → ℝ} (hw : ∀ i, 0 < w i)
    (hp : ∀ i s, 0 ≤ p i s) {i : I} {s : S} (hi : 0 < p i s) :
    0 < barycenter w p s := by
  have hle : w i * p i s ≤ barycenter w p s :=
    Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hw j)) (hp j s))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_pos (hw i) hi) hle

theorem barycenter_probability {I S : Type*} [Fintype I] [Fintype S]
    {w : I → ℝ} {p : I → S → ℝ} (hw : Probability w)
    (hp : ∀ i, Probability (p i)) : Probability (barycenter w p) := by
  constructor
  · exact barycenter_nonneg hw.1 (fun i => (hp i).1)
  · unfold barycenter
    rw [Finset.sum_comm]
    have hnorm : ∀ i, ∑ s, p i s = 1 := fun i => (hp i).2
    simp_rw [← Finset.mul_sum, hnorm, mul_one]
    exact hw.2

private theorem term_barycenter {p m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    entropyTerm p r = entropyTerm p m + entropyTerm m r +
      (p-m)*(Real.log m - Real.log r) := by
  by_cases hp0 : p = 0 <;> simp [entropyTerm, hp0, ne_of_gt hm] <;> ring

theorem barycenter_cell {I : Type*} [Fintype I]
    {w p : I → ℝ} {r : ℝ} (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i, 0 ≤ p i) (hr : 0 ≤ r)
    (hs : 0 < (∑ i, w i*p i) → 0 < r) :
    (∑ i, w i*entropyTerm (p i) r) =
      (∑ i, w i*entropyTerm (p i) (∑ j, w j*p j)) +
      entropyTerm (∑ i, w i*p i) r := by
  let m := ∑ i, w i*p i
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (hp i)
  by_cases hm : m = 0
  · have hp0 : ∀ i, p i = 0 := by
      intro i
      have hle : w i*p i ≤ m :=
        Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hw j)) (hp j))
          (Finset.mem_univ i)
      have hz : w i*p i = 0 := le_antisymm (by simpa [hm] using hle)
        (mul_nonneg (le_of_lt (hw i)) (hp i))
      exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (hw i))
    change (∑ i, w i*entropyTerm (p i) r) =
      (∑ i, w i*entropyTerm (p i) m) + entropyTerm m r
    simp [hp0, hm, entropyTerm, ← Finset.sum_mul, hws]
  · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
    have hrpos : 0 < r := hs hmpos
    have hcancel : ∑ i, w i*(p i-m) = 0 := by
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, m]
    change (∑ i, w i*entropyTerm (p i) r) =
      (∑ i, w i*entropyTerm (p i) m) + entropyTerm m r
    calc
      _ = ∑ i, (w i*entropyTerm (p i) m + w i*entropyTerm m r +
          (w i*(p i-m))*(Real.log m-Real.log r)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [term_barycenter hmpos hrpos]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hws, hcancel,
          one_mul, zero_mul, add_zero]

/-- The common-core forward-KL barycenter has an exact, not asymptotic, gap. -/
theorem barycenter_identity {I S : Type*} [Fintype I] [Fintype S]
    {w : I → ℝ} {p : I → S → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (hs : Dominates r (barycenter w p)) :
    (∑ i, w i * entropy (p i) r) = js w p + entropy (barycenter w p) r := by
  calc
    _ = ∑ s, ∑ i, w i * entropyTerm (p i s) (r s) := by
      simp only [entropy, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ s, ((∑ i, w i * entropyTerm (p i s) (barycenter w p s)) +
        entropyTerm (barycenter w p s) (r s)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact barycenter_cell hw hws (fun i => hp i s) (hr s) (hs s)
    _ = _ := by
      simp only [js, entropy, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

/-- Complete gap formula for the original weighted forward-KL objective. -/
theorem loss_decomposition {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    loss w p a r b = js w p + entropy (barycenter w p) r + conditionalGap w p a b := by
  have hlocal : ∀ i, jointEntropy (p i) r (a i) (b i) =
      entropy (p i) r + ∑ s, p i s * entropy (a i s) (b i s) := by
    intro i
    unfold jointEntropy entropy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact entropy_chain (hp i s) (hr s) (ha i s) (hb i s)
      (fun h => hs s (barycenter_positive hw hp h)) (hc i s)
  calc
    loss w p a r b = (∑ i, w i * entropy (p i) r) + conditionalGap w p a b := by
      simp only [loss, hlocal, mul_add, Finset.sum_add_distrib, conditionalGap,
        Finset.mul_sum, mul_assoc]
    _ = _ := by rw [barycenter_identity hw hws hp hr hs]

theorem conditionalGap_nonneg {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i s, 0 ≤ p i s)
    (ha : ∀ i s x, 0 ≤ a i s x) (hb : ∀ i s x, 0 ≤ b i s x)
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    0 ≤ conditionalGap w p a b := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro s _
  by_cases hz : p i s = 0
  · simp [hz]
  · exact mul_nonneg (mul_nonneg (hw i) (hp i s))
      (entropy_nonneg (ha i s) (hb i s)
        (hc i s (lt_of_le_of_ne (hp i s) (Ne.symm hz))))

/-- Sharp lower bound; structural zeros are allowed. -/
theorem loss_lower_bound {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    js w p ≤ loss w p a r b := by
  rw [loss_decomposition hw hws hp hr ha hb hs hc]
  have h₁ := entropy_nonneg (barycenter_nonneg (fun i => le_of_lt (hw i)) hp) hr hs
  have h₂ := conditionalGap_nonneg (fun i => le_of_lt (hw i)) hp
    (fun i s => (ha i s).1) (fun i s => (hb i s).1) hc
  linarith

/-- Exact attainment: retain the conditional laws and replace only the core marginal. -/
theorem loss_attained {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a : I → S → A → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (ha : ∀ i s, Probability (a i s)) :
    loss w p a (barycenter w p) a = js w p := by
  rw [loss_decomposition hw hws hp
    (barycenter_nonneg (fun i => le_of_lt (hw i)) hp) ha ha
    (fun _ h => h) (fun _ _ _ _ h => h)]
  simp [conditionalGap]

/-- These two facts give the complete family of optimal local marginals. -/
theorem loss_eq_iff {I S A : Type*} [Fintype I] [Fintype S] [Fintype A]
    {w : I → ℝ} {p : I → S → ℝ} {a b : I → S → A → ℝ} {r : S → ℝ}
    (hw : ∀ i, 0 < w i) (hws : ∑ i, w i = 1)
    (hp : ∀ i s, 0 ≤ p i s) (hr : ∀ s, 0 ≤ r s)
    (ha : ∀ i s, Probability (a i s)) (hb : ∀ i s, Probability (b i s))
    (hs : Dominates r (barycenter w p))
    (hc : ∀ i s, 0 < p i s → Dominates (b i s) (a i s)) :
    loss w p a r b = js w p ↔
      r = barycenter w p ∧ ∀ i s, 0 < p i s → a i s = b i s := by
  have hm := barycenter_nonneg (fun i => le_of_lt (hw i)) hp
  have hterm : ∀ i s, 0 ≤ w i*p i s*entropy (a i s) (b i s) := by
    intro i s
    by_cases hz : p i s = 0
    · simp [hz]
    · exact mul_nonneg (mul_nonneg (le_of_lt (hw i)) (hp i s))
        (entropy_nonneg (ha i s).1 (hb i s).1
          (hc i s (lt_of_le_of_ne (hp i s) (Ne.symm hz))))
  have he := entropy_nonneg hm hr hs
  have hg : 0 ≤ conditionalGap w p a b :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun s _ => hterm i s))
  constructor
  · intro h
    have hd := loss_decomposition hw hws hp hr ha hb hs hc
    have he0 : entropy (barycenter w p) r = 0 := by linarith
    have hg0 : conditionalGap w p a b = 0 := by linarith
    refine ⟨((entropy_zero_iff hm hr hs).mp he0).symm, ?_⟩
    intro i s hpis
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun s _ => hterm i s))).mp hg0
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s (_ : s ∈ Finset.univ) => hterm i s)).mp (hi0 i (Finset.mem_univ i))
    have hh : entropy (a i s) (b i s) = 0 :=
      (mul_eq_zero.mp (hs0 s (Finset.mem_univ s))).resolve_left
        (ne_of_gt (mul_pos (hw i) hpis))
    exact (entropy_zero_iff (ha i s).1 (hb i s).1 (hc i s hpis)).mp hh
  · rintro ⟨hrm, hab⟩
    rw [loss_decomposition hw hws hp hr ha hb hs hc, hrm, entropy_self]
    have hg0 : conditionalGap w p a b = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro s _
      by_cases hz : p i s = 0
      · simp [hz]
      · rw [hab i s (lt_of_le_of_ne (hp i s) (Ne.symm hz)), entropy_self]
        ring
    rw [hg0]
    ring

/-- Zero achievable discrepancy is exactly agreement of all induced core laws. -/
theorem js_zero_iff {I S : Type*} [Fintype I] [Fintype S]
    {w : I → ℝ} {p : I → S → ℝ}
    (hw : ∀ i, 0 < w i) (hp : ∀ i s, 0 ≤ p i s) :
    js w p = 0 ↔ ∀ i, p i = barycenter w p := by
  have hm := barycenter_nonneg (fun i => le_of_lt (hw i)) hp
  have hs : ∀ i, Dominates (barycenter w p) (p i) :=
    fun _ _ h => barycenter_positive hw hp h
  have he : ∀ i, 0 ≤ entropy (p i) (barycenter w p) :=
    fun i => entropy_nonneg (hp i) hm (hs i)
  constructor
  · intro hz i
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => mul_nonneg (le_of_lt (hw i)) (he i))).mp hz
    have hei : entropy (p i) (barycenter w p) = 0 :=
      (mul_eq_zero.mp (hterms i (Finset.mem_univ i))).resolve_left (ne_of_gt (hw i))
    exact (entropy_zero_iff (hp i) hm (hs i)).mp hei
  · intro h
    unfold js
    apply Finset.sum_eq_zero
    intro i _
    rw [h i, entropy_self, mul_zero]

end PosteriorAmalgamation
