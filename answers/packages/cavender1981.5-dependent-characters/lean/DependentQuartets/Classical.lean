module
public import DependentQuartets.BinomialLaw
public import DependentQuartets.StochasticOrder
public import DependentQuartets.AdaptiveAttainment
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem independentTail_mono (k : ℕ) (bs : List Block) : Monotone (independentTail k bs) := by
  induction bs with
  | nil =>
    intro a b hab
    simp only [independentTail]
    split_ifs <;> norm_num <;> omega
  | cons B bs ih =>
    intro a b hab
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (ih (Nat.add_le_add_right hab i)) ((binomialDistribution B).nonneg ⟨i,Finset.mem_range.mp hi⟩)

theorem dominated_upper {bs : List Block} (k : ℕ) (X : Experiment bs) (dom : dominated X)
    (t a b s : ℕ) (bound : a+b ≤ s) : rejection k X t a b ≤ independentTail k bs s := by
  induction X generalizing t a b s with
  | stop =>
    simp only [rejection,independentTail]
    split_ifs with hrej htail
    · norm_num
    · have : k ≤ a+b := by omega
      omega
    · norm_num
    · norm_num
  | @step tail B law next ih =>
    change (∑ x, law.mass x*rejection k (next x)
      (t+count B .truth x) (a+count B .wrongA x) (b+count B .wrongB x)) ≤ _
    calc
      _ ≤ ∑ x, law.mass x*independentTail k tail (s+wrongCount B x) := by
        apply Finset.sum_le_sum
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (law.nonneg x)
        exact ih x (dom.2 x) _ _ _ _ (by dsimp [wrongCount]; omega)
      _ ≤ ∑ i : Fin (B.b+1), (binomialDistribution B).mass i*independentTail k tail (s+i) := by
        refine expectation_le_of_tails law (binomialDistribution B) (wrongCount B) Fin.val B.b
          (wrongCount_le B) (fun i => by have := i.isLt; omega) ?_
          (fun d => independentTail k tail (s+d)) ?_
        · intro d
          have same : (∑ i : Fin (B.b+1), if d ≤ i.val then (binomialDistribution B).mass i else 0) =
              ∑ i ∈ Finset.range (B.b+1), if d ≤ i then binMass B i else 0 :=
            Fin.sum_univ_eq_sum_range (fun i => if d ≤ i then binMass B i else 0) (B.b+1)
          rw [same]
          exact dom.1 d
        · intro u v huv
          exact independentTail_mono k tail (Nat.add_le_add_left huv s)
      _ = _ := binomial_average B (fun i => independentTail k tail (s+i))

theorem binomial_patterns_dominated (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode) :
    ∀ d : ℕ, (∑ x : Outcome B, if d ≤ wrongCount B x then
      (countPatterns mode B capB (binomialDistribution B)).mass x else 0) =
      ∑ i ∈ Finset.range (B.b+1), if d ≤ i then binMass B i else 0 := by
  intro d
  have h := count_patterns_counts mode B capB (binomialDistribution B)
    (fun t a b => if d ≤ a+b then (1:ℝ) else 0)
  simp only [wrongCount,mul_ite,mul_one,mul_zero,Nat.add_zero] at h ⊢
  exact h.trans (Fin.sum_univ_eq_sum_range (fun i => if d ≤ i then binMass B i else 0) (B.b+1))

theorem classical_attainment (mode : Sampling) (k : ℕ) :
    ∀ bs : List Block, (∀ B ∈ bs, B.q ≤ cap mode) → ∀ s : ℕ,
      ∃ X : Experiment bs, dominated X ∧ fixedMarginal mode X ∧
        rejection k X 0 s 0 = independentTail k bs s := by
  intro bs
  induction bs with
  | nil =>
    intro caps s
    refine ⟨.stop,True.intro,True.intro,?_⟩
    simp [rejection,independentTail]
  | cons B bs ih =>
    intro caps s
    have capB : B.q ≤ cap mode := caps B (by simp)
    have capsTail : ∀ D ∈ bs, D.q ≤ cap mode := fun D hD => caps D (by simp [hD])
    choose next nextDom nextFixed nextValue using ih capsTail
    let P := binomialDistribution B
    let L := countPatterns mode B capB P
    let X : Experiment (B::bs) := .step B L (fun x => next (s+count B .wrongA x))
    have marg := count_patterns_marginal mode B capB P (binomialDistribution_mean B)
    refine ⟨X,⟨fun d => le_of_eq (binomial_patterns_dominated mode B capB d),fun x => nextDom _⟩,
      ⟨marg,fun x => nextFixed _⟩,?_⟩
    change (∑ x, L.mass x*rejection k (next (s+count B .wrongA x))
      (0+count B .truth x) (s+count B .wrongA x) (0+count B .wrongB x)) = _
    calc
      _ = ∑ x, L.mass x*independentTail k bs (s+count B .wrongA x) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases zero : L.mass x = 0
        · simp [zero]
        · obtain ⟨ht,hb⟩ := count_patterns_bad_support mode B capB P x zero
          rw [ht,hb,Nat.add_zero,nextValue]
      _ = ∑ d : Fin (B.b+1), P.mass d*independentTail k bs (s+d) :=
        count_patterns_counts mode B capB P (fun t a b => independentTail k bs (s+a))
      _ = _ := binomial_average B (fun i => independentTail k bs (s+i))

end DependentQuartets
