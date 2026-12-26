module
public import StarMixture.Pins
@[expose] public noncomputable section
namespace StarMixture
open Finset
variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I]

theorem law_prob (p : Mixture I H A) : probability (law p) := by
  constructor
  · intro a
    exact sum_nonneg fun h _ => mul_nonneg (p.root.1 _) (prod_nonneg fun i _ => (p.rows h i).1 _)
  unfold law
  rw [sum_comm]
  convert p.root.2 using 1
  apply sum_congr rfl
  intro h _
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : I => A) (p.r h)]
  simp [fun i => (p.rows h i).2]

variable [DecidableEq H]

omit [Fintype H] in
theorem row_on (e : A ↪ H) (r : A → ℝ) (a : A) :
    extendRow e r (e a) = r a := by
  classical
  simp [extendRow,e.injective.eq_iff]

theorem row_prob (e : A ↪ H) (r : A → ℝ) (h : probability r) :
    probability (extendRow e r) := by
  constructor
  · intro j
    apply sum_nonneg
    intro a _
    split
    · exact h.1 _
    exact le_rfl
  unfold extendRow
  rw [sum_comm]
  simpa using h.2

omit [DecidableEq I] in
theorem star_on (e : A ↪ H) (p : Mixture I H A) (s : I → A) :
    emit e p (e ∘ s) = law p s := by
  simp [emit,law,row_on]

omit [DecidableEq I] in
theorem star_off (e : A ↪ H) (p : Mixture I H A) (t : I → H)
    (h : t ∉ Set.range (fun s : I → A => e ∘ s)) : emit e p t = 0 := by
  have n : ∃ i, ∀ a, e a ≠ t i := by
    by_contra! m
    choose s hs using m
    exact h ⟨s,funext hs⟩
  obtain ⟨i,u⟩ := n
  unfold emit
  apply sum_eq_zero
  intro b _
  have z : extendRow e (p.r b i) (t i) = 0 := by
    simp [extendRow,u]
  rw [prod_eq_zero (f := fun j => extendRow e (p.r b j) (t j)) (mem_univ i) z,mul_zero]

theorem star_prob (e : A ↪ H) (p : Mixture I H A) : probability (emit e p) := by
  let q : Mixture I H H := ⟨p.w,fun h i => extendRow e (p.r h i),p.root,
    fun h i => row_prob e _ (p.rows h i)⟩
  exact law_prob q

theorem star_error (e : A ↪ H) (p q : Mixture I H A) :
    full (emit e p) (emit e q) = full (law p) (law q) := by
  have inj : Function.Injective (fun s : I → A => e ∘ s) := by
    intro a b z
    exact funext fun i => e.injective (congrFun z i)
  unfold full
  symm
  apply Fintype.sum_of_injective _ inj
  · intro b hb
    simp only [star_off e p b hb,star_off e q b hb,sub_zero,abs_zero]
  intro i
  rw [star_on,star_on]

theorem star_transfer (e : A ↪ H) (p q : Mixture I H A) (ε : ℝ) (h : 0 ≤ ε)
    (s : supported (law p) (law q)) (k : relative (law p) (law q) ≤ ε^2/2) :
    probability (emit e q) ∧ full (emit e p) (emit e q) ≤ ε := by
  refine ⟨star_prob e q,?_⟩
  rw [star_error]
  exact transfer _ _ (law_prob p) (law_prob q) s ε h k

end StarMixture
