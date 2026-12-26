module

public import SplitRecall.Common
public import SplitRecall.Packing
public import SplitRecall.Variation

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


variable {O : Type*} [Fintype O] {r m h k : ℕ}

noncomputable def prize (rho : ℝ) (E : Estimator A r m h k O) (s : Fin r → Bool) (o : O) :=
  if rho * splitBudget r m h ≤ ((E.report o ∩ fullSplits s).card : ℝ) then (1 : ℝ) else 0

noncomputable def payoff (rho : ℝ) (E : Estimator A r m h k O) (s : Fin r → Bool)
    (x : Alignment A r m h k) := avg (E.law x) (prize rho E s)

theorem success_avg (rho : ℝ) (E : Estimator A r m h k O) (s : Fin r → Bool) :
    success pi P rho E s = avg (alignmentLaw pi P s) (payoff rho E s) := by
  simp [success,payoff,prize,avg]

theorem payoff_range (rho : ℝ) (E : Estimator A r m h k O) (s : Fin r → Bool)
    (x : Alignment A r m h k) :
    0 ≤ payoff rho E s x ∧ payoff rho E s x ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro o _
    apply mul_nonneg ((E.law_valid x).1 o)
    unfold prize; split <;> norm_num
  apply avg_bound (E.law_valid x)
  intro o; unfold prize; split <;> norm_num

open SplitRecallResult in
theorem blind_payoff {rho : ℝ} (hr : 0 < r) (hp : 0 < rho) (hq : rho ≤ 1)
    (hm : ((2*r*2^h : ℕ) : ℝ) ≤ rho * splitBudget r m h / 2)
    (hlarge : 8/rho ≤ (2 : ℝ)^r) (E : Estimator A r m h k O)
    (Q : Alignment A r m h k → ℝ) (v : validLaw Q) :
    ∃ s, avg Q (payoff rho E s) ≤ 1/4 := by
  have low (o : O) : ∑ s, prize rho E s o ≤ 2/rho := by
    simp only [prize,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact report_packing r m h hr rho hp hq hm _ (E.budget o)
  have a : ∑ s, avg Q (payoff rho E s) ≤ 2/rho := by
    rw [← avg_sum Q (fun x s => payoff rho E s x)]
    apply avg_bound v
    intro x
    unfold payoff
    rw [← avg_sum (E.law x) (fun o s => prize rho E s o)]
    exact avg_bound (E.law_valid x) low
  by_contra! n
  have z := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin r → Bool)))
    univ_nonempty (fun i _ => n i)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at z
  have u : 8 / rho = 4 * (2/rho) := by ring
  linarith

theorem alignment_valid (hP : stationary pi P) (s : Fin r → Bool) (m h k : ℕ) :
    validLaw (alignmentLaw (p := m) (h := h) (length := k) pi P s) :=
  product_valid (fun _ : Fin k => leaf_valid hP r m h s)

theorem bounded_success (pi : A → ℝ) (P : A → A → ℝ) (hP : stationary pi P)
    (rho : ℝ) (hρ : 0 < rho) (hρ' : rho ≤ 1) (r p h length : ℕ)
    (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (Q : (Leaf r p h → A) → ℝ) (v : validLaw Q)
    (d : ℝ) (k : ∀ s, supportedBy (leafLaw pi P s) Q ∧ relEntropy (leafLaw pi P s) Q ≤ d)
    (hk : (length : ℝ) * d ≤ 1 / 16)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  let V := productLaw (fun _ : Fin length => Q)
  have vv : validLaw V := product_valid (fun _ : Fin length => v)
  obtain ⟨s,b⟩ := blind_payoff hr hρ hρ' hm hlarge E V vv
  let F := alignmentLaw (p := p) (h := h) (length := length) pi P s
  have vf := alignment_valid hP s p h length
  have pv := leaf_valid hP r p h s
  have d : relEntropy F V = (length : ℝ) * relEntropy (leafLaw pi P s) Q := by
    have t := kl_product (fun _ : Fin length => pv) (fun _ => (k s).1)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    exact t
  have c : relEntropy F V ≤ 1 / 16 := by
    rw [d]
    exact (mul_le_mul_of_nonneg_left (k s).2 (Nat.cast_nonneg length)).trans hk
  have sup : supportedBy F V :=
    support_product (fun _ : Fin length => pv) (fun _ => (k s).1)
  have g := (avg_gap vf vv sup _ (payoff_range rho E s)).trans c
  refine ⟨s,?_⟩
  rw [success_avg]
  nlinarith [sq_nonneg (avg V (payoff rho E s) - 1/4)]

end SplitRecall

namespace SplitRecallResult

open SplitRecall Finset

theorem polynomial_recall_stem {A O : Type*} [Fintype A] [Fintype O]
    (pi : A → ℝ) (P : A → A → ℝ) (eta rho : ℝ) (hP : stationary pi P)
    (hη : 0 < 2 * eta) (hη' : 2 * eta < 1)
    (hcontract : contractsEntropy pi P eta) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : (length : ℝ) * r * eta * entropy pi * (2 * eta) ^ h ≤ 1 / 32)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  have ep : 0 ≤ eta := by linarith
  obtain ⟨Q,v,k⟩ := common_leaf_law_stem pi P eta hP ep hcontract r p h
  apply bounded_success pi P hP rho hρ hρ' r p h length hr hlarge hm Q v _ k _ E
  rw [min_eq_right (show eta ≤ 1 by linarith)]
  linarith only [hk]

theorem polynomial_recall_lower {A O : Type*} [Fintype A] [Fintype O]
    (pi : A → ℝ) (P : A → A → ℝ) (eta rho : ℝ) (hP : stationary pi P)
    (hη : 0 < 2 * eta) (hη' : 2 * eta < 1) (hπ : 0 < entropy pi)
    (hcontract : contractsEntropy pi P eta) (hρ : 0 < rho) (hρ' : rho ≤ 1)
    (r p h length : ℕ) (hr : 0 < r) (hlarge : 8 / rho ≤ (2 : ℝ) ^ r)
    (hm : ((2 * r * 2 ^ h : ℕ) : ℝ) ≤ rho * splitBudget r p h / 2)
    (hk : (length : ℝ) * r * entropy pi * (2 * eta) ^ h ≤ 1 / 16)
    (E : Estimator A r p h length O) :
    ∃ bits : Fin r → Bool, success pi P rho E bits ≤ 1 / 2 := by
  apply polynomial_recall_stem pi P eta rho hP hη hη' hcontract hρ hρ' r p h length hr hlarge hm _ E
  have h1 := mul_le_mul_of_nonneg_right hη'.le
    (by positivity : 0 ≤ (length : ℝ) * r * entropy pi * (2*eta)^h)
  linarith

end SplitRecallResult
