module

public import CalibratedGap.Kingman
public import CalibratedGap.Algebra

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {d : ℕ}

lemma pathBound (m ell r : ℕ) (h : ell+r ≤ m) (j : Fin d) :
    DegreeBound (fun a => if j = a then kingmanRate m else 0)
      (fun x => pathPolynomial ell r (x j)) := by
  unfold pathPolynomial
  apply sumBound
  intro i hi
  let c := 1 / ∏ k ∈ (Icc ell (ell+r)).erase i,
    ((kingmanRate k : ℚ) - kingmanRate i)
  let e := fun a => if j = a then kingmanRate i else 0
  have he : ∀ a, e a ≤ if j = a then kingmanRate m else 0 := by
    have hr : kingmanRate i ≤ kingmanRate m := by
      unfold kingmanRate
      rw [← Nat.choose_two_right,← Nat.choose_two_right]
      exact Nat.choose_le_choose 2 ((mem_Icc.mp hi).2.trans h)
    intro a
    unfold e
    split <;> simp [hr]
  convert monomialBound c e he using 1
  funext x
  have hh : (∏ a, x a ^ e a) = x j ^ kingmanRate i := by
    rw [prod_eq_single j]
    · simp [e]
    · intro a _ ha
      simp [e,Ne.symm ha]
    · simp
  rw [hh]
  simp [c, div_eq_mul_inv, mul_comm]

/-- `thm:history` Finite histories evaluate to the sum of ordered merger masses times rational root weights. -/
theorem historyLaw {H : Type} (hs : Finset H) (root : H → ℚ)
    (ell r : H → Fin d → ℕ) (h : ∀ u ∈ hs, ∀ j, 1 ≤ ell u j)
    (t : Fin d → ℝ) (ht : ∀ j, 0 ≤ t j) :
    historyPolynomial hs root ell r (fun j => Real.exp (-t j)) =
      ∑ u ∈ hs, (root u : ℝ) * ∏ j, mergerMass (ell u j) (r u j) (t j) := by
  apply sum_congr rfl
  intro u hu
  congr 1
  apply prod_congr rfl
  exact fun j _ => (prescribed_kingman_path _ _ (h u hu j) _ (ht j)).symm

/-- `thm:history` The coordinate degree is bounded by the rate at the maximal descendant lineage count. -/
theorem historyBound {H : Type} (hs : Finset H) (root : H → ℚ)
    (ell r : H → Fin d → ℕ) (m : Fin d → ℕ)
    (h : ∀ u ∈ hs, ∀ j, ell u j + r u j ≤ m j) :
    DegreeBound (fun j => kingmanRate (m j)) (historyPolynomial hs root ell r) := by
  unfold historyPolynomial
  apply sumBound
  intro u hu
  apply DegreeBound.scale
  have E : (∑ j, fun a => if j = a then kingmanRate (m j) else 0) =
      fun a => kingmanRate (m a) := by ext; simp
  rw [← E]
  apply prodBound
  exact fun j _ => pathBound _ _ _ (h u hu j) j

/-- `thm:poly` Rational rewards for complete genealogy tuples inherit the sum of the coordinate degree bounds. -/
theorem rewardBound {L : ℕ} {G : Type} [Fintype G]
    (q : Fin L → G → (Fin d → ℝ) → ℝ)
    (D : Fin L → Fin d → ℕ) (h : ∀ i g, DegreeBound (D i) (q i g))
    (W : (Fin L → G) → ℚ) :
    DegreeBound (∑ i, D i) (fun x => ∑ g, (W g : ℝ) * ∏ i, q i (g i) x) := by
  apply sumBound
  exact fun g _ => (prodBound (f := fun i => q i (g i)) (b := D)
    univ (fun i _ => h i _)).scale (W g)

/-- `thm:poly` Independent finite rational reporting channels preserve the same degree bounds. -/
theorem reportBound {L : ℕ} {G B : Type} [Fintype G] [Fintype B]
    (q : Fin L → G → (Fin d → ℝ) → ℝ)
    (D : Fin L → Fin d → ℕ) (h : ∀ i g, DegreeBound (D i) (q i g))
    (K : Fin L → G → B → ℚ) (T : (Fin L → B) → ℝ) (a : ℝ) :
    DegreeBound (∑ i, D i) (fun x => ∑ w : Fin L → B, if a ≤ T w then
      ∏ i, ∑ g, (K i g (w i) : ℝ) * q i g x else 0) := by
  apply sumBound
  intro w _
  by_cases hw : a ≤ T w
  · simp only [ite_eq_left hw]
    apply prodBound
    exact fun i _ => sumBound univ (fun g _ => (h i g).scale _)
  · simp only [ite_eq_right hw]
    simpa using constantBound (D := ∑ i, D i) 0

/-- `thm:poly` A common rational polynomial genealogy table gives a rational bank tail. -/
theorem finite_channel_tail_polynomial {L d : ℕ} {G B : Type}
    [Fintype G] [Fintype B] (q : G → Coeff d) (K : Fin L → G → B → ℚ)
    (T : (Fin L → B) → ℝ) (a : ℝ) :
    ∃ P : Coeff d, ∀ x : Fin d → ℝ,
      eval P x = ∑ w : Fin L → B, if a ≤ T w then
        ∏ i : Fin L, ∑ g : G, (K i g (w i) : ℝ) * eval (q g) x else 0 := by
  let D := fun j => ∑ g, ∑ e ∈ (q g).support, e j
  have h (g : G) : DegreeBound D (eval (q g)) := by
    refine ⟨q g, fun _ => rfl, ?_⟩
    intro e he j
    exact le_trans (single_le_sum (f := fun e => e j) (fun _ _ => Nat.zero_le _) he)
      (single_le_sum (f := fun g => ∑ e ∈ (q g).support, e j)
        (fun _ _ => Nat.zero_le _) (mem_univ g))
  obtain ⟨P,hp,_⟩ := reportBound (fun _ g => eval (q g)) (fun _ => D)
    (fun _ => h) K T a
  exact ⟨P,hp⟩

end CalibratedGap
