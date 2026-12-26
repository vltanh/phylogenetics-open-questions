module
public import SlowSites.Tails
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

theorem pilotBound {P H J : Type} [Fintype P] [Fintype H] [Fintype J]
    (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ) (a : P → ℝ)
    (h : Pilot D C μ X a) :
    risk μ (fun w => ¬ PilotOK D C (empirical X w)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol := by
  let F := fun x w => (Fintype.card J:ℝ)*C.tol <
    |(∑ j, X x j w) - ∑ _j : J, a x|
  have bound (x : P) : risk μ (F x) ≤ tail (Fintype.card J) C.tol := by
    simpa only [F,card_univ] using concentration μ univ (X x) (fun _ => a x) C.tol
      (h.independent x) (fun j _ => h.expectation x j) (fun j _ => h.bounded x j) h.tol h.limit
  rw [← card_univ]
  apply many μ _ univ F _ _ (fun x _ => bound x)
  intro w bad
  by_contra! hall
  apply bad
  intro x
  have m := not_lt.mp (hall x (mem_univ x) : ¬ F x w)
  rw [sum_const,nsmul_eq_mul,card_univ] at m
  have n : (0:ℝ) < Fintype.card J := by exact_mod_cast h.trials
  obtain ⟨l,u⟩ := abs_le.mp m
  unfold empirical
  constructor
  · rw [le_div_iff₀ n]
    linarith [mul_le_mul_of_nonneg_left (h.law x).1 n.le]
  rw [div_le_iff₀ n]
  linarith [mul_le_mul_of_nonneg_left (h.law x).2 n.le]

theorem selectionBound {P I Ω : Type} [Fintype I] [Fintype Ω]
    (D : Layout P) (ν : Law Ω) (r : I → ℝ) (Y : I → P → Ω → ℝ)
    (model : Panel D ν r Y) (S : Finset P) (h : Sparse D S)
    (η ε : ℝ) (pos : 0 < η) (sep : separated r η) (lo : 0 < ε) (hi : ε ≤ 1)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty) :
    risk ν (fun w => choose S Y ε w ≠ slow r) ≤ Fintype.card I * tail S.card ε := by
  let F := fun i w => S.card * ε < |(∑ x ∈ S, Y i x w) - profile D S (r i)|
  have b (i : I) : risk ν (F i) ≤ tail S.card ε :=
    concentration ν S (Y i) _ ε (model.independent S h i)
      (fun x _ => model.expectation i x) (fun x _ => model.bounded i x) lo hi
  rw [← card_univ]
  apply many ν _ univ F _ _ (fun i _ => b i)
  intro w bad
  by_contra! hall
  exact bad (classify D S h r _ η ε pos sep width enough someSlow
    (fun i => not_lt.mp (hall i (mem_univ i))))

lemma riskOne {Ω : Type} [Fintype Ω] (ν : Law Ω) (E : Ω → Prop) : risk ν E ≤ 1 := by
  rw [← const ν 1]
  apply mono
  intro w
  by_cases h : E w <;> simp [h]

lemma combine {H Ω : Type} [Fintype H] [Fintype Ω] (μ : Law H) (ν : Law Ω)
    (A : H → Prop) (E : H → Ω → Prop) (u v : ℝ) (pos : 0 ≤ v)
    (pilot : risk μ A ≤ u) (ok : ∀ w, ¬A w → risk ν (E w) ≤ v) :
    mean μ (fun w => risk ν (E w)) ≤ u + v := by
  have h (w : H) : risk ν (E w) ≤ 1 * flag A w + v := by
    by_cases a : A w
    · simp [flag,a]
      exact (riskOne ν _).trans (le_add_of_nonneg_right pos)
    simpa [flag,a] using ok w a
  apply (mono μ h).trans
  rw [lin,one_mul]
  exact add_le_add_left pilot _

end SlowSites
