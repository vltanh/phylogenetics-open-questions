module
public import CamusQuartetStop.MonitoringDefs
public import CamusQuartetStop.Sample
import Mathlib.Tactic

@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset
open scoped Classical

theorem coupledBias {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : isLaw p)
    (X Y : Ω → Resolution) (η : ℝ)
    (herr : (∑ z, if X z ≠ Y z then p z else 0) ≤ η) (q r : Resolution) :
    |(∑ z, p z * ((if X z = q then 1 else 0) - (if X z = r then 1 else 0))) -
      ∑ z, p z * ((if Y z = q then 1 else 0) - (if Y z = r then 1 else 0))| ≤ 2 * η := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases h : X z = Y z
  · simp [h]
  · rw [ite_eq_left h,← mul_sub,abs_mul,abs_of_nonneg (hp.1 z),mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hp.1 z)
    split_ifs <;> norm_num

theorem completeFilter {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η)
    (outside : Finset (A × Resolution))
    (strong : ∀ z ∈ population outside truth, 2 * ε + 4 * η < excess (truth z.1) z.2) :
    (∑ x : Fin ℓ → A → Resolution,
      if observed outside x (ε + 2 * η) ≠ population outside truth then
        ∏ j, law j (x j) else 0) ≤
    6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  refine le_trans ?_ (simultaneous_filter law truth hlaw htruth hℓ ε η hε hη herror)
  unfold simultaneousFailure
  refine sum_le_sum fun x _ => ?_
  have hn : 0 ≤ ∏ j, law j (x j) := prod_nonneg fun j _ => (hlaw j).1 _
  split_ifs with ne bad
  · exact le_rfl
  · exfalso
    apply ne
    ext z
    constructor
    · intro hz
      obtain ⟨ho,ht⟩ := mem_filter.mp hz
      have pos : 0 ≤ excess (truth z.1) z.2 := by
        rcases z with ⟨a,q⟩
        fin_cases q <;> simp [excess]
      exact mem_filter.mpr ⟨ho,lt_of_le_of_ne pos
        (fun h => bad ⟨z.1,z.2,Or.inl ⟨ht,h.symm⟩⟩)⟩
    · intro hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, by
        by_contra ht
        exact bad ⟨z.1,z.2,Or.inr ⟨strong z hz,ht⟩⟩⟩
  · exact hn
  · exact le_rfl

theorem prefixFactor {A : Type*} {n : ℕ} (x : Fin n → A → Resolution)
    (a : A) (q r : Resolution) (hne : q ≠ r) (k : ℕ) :
    (∏ i : Fin n, if i.val < k then factor a q r (x i) else 1) =
      (3/2 : ℝ) ^ (univ.filter fun i : Fin n => i.val < k ∧ x i a = q).card *
      (1/2 : ℝ) ^ (univ.filter fun i : Fin n => i.val < k ∧ x i a = r).card := by
  have step (i : Fin n) :
      (if i.val < k then factor a q r (x i) else 1) =
      (if i.val < k ∧ x i a = q then (3/2:ℝ) else 1) *
      (if i.val < k ∧ x i a = r then (1/2:ℝ) else 1) := by
    by_cases h : i.val < k
    · by_cases e : x i a = q
      · norm_num [factor,h,e,hne]
      · by_cases f : x i a = r
        · norm_num [factor,h,f,hne.symm]
        · norm_num [factor,h,e,f]
    · simp [h]
  simp_rw [step]
  rw [prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const]

theorem independentTriangle :
    let p : ℝ := 99/100
    let γ : ℝ := 3/4
    let y := p * (γ^2 * (99/100) + (1-γ)^2 * (99/200) + γ * (1-γ) * (3-1/2)) / 3
    let t : Resolution → ℝ := ![1-2*y, y, y]
    isLaw t ∧ t 0 = 48427/160000 ∧ t 1 = 111573/320000 ∧
    excess t 1 = 14719/320000 ∧ excess t 2 = 14719/320000 := by
  dsimp only
  unfold isLaw
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro q
    fin_cases q <;> norm_num
  all_goals norm_num [excess,Resolution,Fin.sum_univ_succ,max_def]

end CamusQuartetStop
