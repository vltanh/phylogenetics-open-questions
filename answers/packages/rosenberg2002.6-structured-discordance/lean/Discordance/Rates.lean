module

public import Discordance.Comparison
public import Discordance.RateDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {I K J : Type*}

lemma node_cost (a : I → J → ℝ) (S : Finset I) :
    node (survival a) S = fun j => Real.exp (-integratedCost a S j) := by
  funext j
  simp only [node, survival, ← Real.exp_sum, sum_neg_distrib, integratedCost]

lemma equal_cost_iff (a : I → J → ℝ) (S : Finset I) (v : J → ℝ) :
    node (survival a) S = (fun j => Real.exp (-v j)) ↔ integratedCost a S = v := by
  rw [node_cost]
  constructor
  · intro h
    funext j
    exact neg_injective (Real.exp_injective (congrFun h j))
  · exact fun h => by rw [h]

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma left_balance (a : I → J → ℝ) (b : K → J → ℝ) {R : Blocks I K} (hr : realizes a b R)
    (f : Finset I → ℝ) (i : Finset I ⊕ Finset K) :
    (∑ S, if R (.inl S) i then contrast f S else 0) =
    spectrum (survival a) f (fun j => Real.exp (-allCosts a b i j)) := by
  refine sum_congr rfl fun S _ => ?_
  rw [equal_cost_iff, hr]
  rfl

omit [Fintype I] [DecidableEq I] in
lemma right_balance (a : I → J → ℝ) (b : K → J → ℝ) {R : Blocks I K} (hr : realizes a b R)
    (g : Finset K → ℝ) (i : Finset I ⊕ Finset K) :
    (∑ S, if R (.inr S) i then contrast g S else 0) =
    spectrum (survival b) g (fun j => Real.exp (-allCosts a b i j)) := by
  refine sum_congr rfl fun S _ => ?_
  rw [equal_cost_iff, hr]
  rfl

omit [DecidableEq I] in
lemma node_of_mem {x : I → J → ℝ} {u : J → ℝ} (h : u ∈ nodes x) :
    ∃ S, node x S = u := by
  obtain ⟨S, _, he⟩ := mem_image.mp h
  exact ⟨S, he⟩

variable [Fintype J]

/-- `thm:locus` All rate collisions are described by equal aggregate contrasts at equal costs. -/
theorem rate_locus (a : I → J → ℝ) (b : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    observation (survival a) f = observation (survival b) g ↔
    ∃ R : Blocks I K, realizes a b R ∧ balances f g R := by
  rw [panel_match]
  constructor
  · intro h
    let R : Blocks I K := fun i k => allCosts a b i = allCosts a b k
    have hr : realizes a b R := fun _ _ => Iff.rfl
    refine ⟨R, hr, fun i => ?_⟩
    rw [left_balance _ _ hr, right_balance _ _ hr, h]
  · rintro ⟨R, hr, hb⟩
    have he (i) := hb i
    simp_rw [left_balance _ _ hr, right_balance _ _ hr] at he
    funext u
    by_cases hu : u ∈ nodes (survival a)
    · obtain ⟨S, rfl⟩ := node_of_mem hu
      rw [node_cost]
      exact he (.inl S)
    by_cases hv : u ∈ nodes (survival b)
    · obtain ⟨S, rfl⟩ := node_of_mem hv
      rw [node_cost]
      exact he (.inr S)
    rw [spectrum_away _ _ hu, spectrum_away _ _ hv]

lemma grid_response (a : I → J → ℝ) (f : Finset I → ℝ) (n : J → ℕ) :
    responseAt a f (fun j => n j) = observation (survival a) f n := by
  unfold responseAt observation
  congr 1
  funext i
  simp only [moment, survival, ← Real.exp_natCast_mul, ← Real.exp_sum,
    Real.exp_eq_exp, ← sum_neg_distrib]
  exact sum_congr rfl (fun j _ => by ring)

lemma continuous_moments (a : I → J → ℝ) (f : Finset I → ℝ) (t : J → ℝ)
    (U : Finset (J → ℝ)) (h : nodes (survival a) ⊆ U) :
    responseAt a f t = ∑ u ∈ U, Real.exp (∑ j, Real.log (u j) * t j) *
      spectrum (survival a) f u := by
  unfold responseAt
  rw [expected_contrast]
  simp only [spectrum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single_of_mem (node (survival a) S) (h (node_mem _ _)) (fun b _ hb => by
    simp [Ne.symm hb])]
  simp only [↓reduceIte]
  congr 1
  simp only [node_cost, Real.log_exp, ← Real.exp_sum, Real.exp_eq_exp,
    integratedCost, sum_neg_distrib, neg_mul, sum_mul]
  rw [sum_comm]

/-- `thm:continuous` Integer samples through the finite cutoff decide equality at every real exposure. -/
theorem real_cutoff (a : I → J → ℝ) (b : K → J → ℝ)
    (f : Finset I → ℝ) (g : Finset K → ℝ) :
    (∀ n, degreeOf n ≤ 2^Fintype.card I + 2^Fintype.card K - 2 →
      observation (survival a) f n = observation (survival b) g n) ↔
    (∀ t : J → ℝ, (∀ j, 0 ≤ t j) → responseAt a f t = responseAt b g t) := by
  constructor
  · rw [panel_cutoff, panel_match]
    intro h t _
    let U := nodes (survival a) ∪ nodes (survival b)
    rw [continuous_moments a f t U subset_union_left, continuous_moments b g t U subset_union_right, h]
  · intro h n _
    rw [← grid_response, ← grid_response]
    exact h _ (fun _ => Nat.cast_nonneg _)

end Discordance.Proof
