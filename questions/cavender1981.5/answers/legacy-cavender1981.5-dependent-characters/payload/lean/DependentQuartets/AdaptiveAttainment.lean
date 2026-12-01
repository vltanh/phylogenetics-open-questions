module
public import DependentQuartets.AdaptiveUpper
public import DependentQuartets.CountPatterns
public import DependentQuartets.HullLaw
public import DependentQuartets.UniformCountPatterns
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

theorem count_patterns_bad_support (mode : Sampling) (B : Block) (capB : B.q ≤ cap mode)
    (P : Law (Fin (B.b+1))) (x : Outcome B)
    (nonzero : (countPatterns mode B capB P).mass x ≠ 0) :
    count B .truth x = 0 ∧ count B .wrongB x = 0 := by
  let L := countPatterns mode B capB P
  have zero : (∑ y : Outcome B, L.mass y*((count B .truth y+count B .wrongB y:ℕ):ℝ)) = 0 := by
    have h := count_patterns_counts mode B capB P (fun t a b => ((t+b:ℕ):ℝ))
    simpa only [Nat.zero_add,Nat.cast_zero,mul_zero,Finset.sum_const_zero] using h
  have point := (Finset.sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ Finset.univ) =>
    mul_nonneg (L.nonneg y) (Nat.cast_nonneg (count B .truth y+count B .wrongB y)))).mp zero x (Finset.mem_univ x)
  have castzero : ((count B .truth x+count B .wrongB x:ℕ):ℝ) = 0 := (mul_eq_zero.mp point).resolve_left nonzero
  have natZero : count B .truth x+count B .wrongB x = 0 := by exact_mod_cast castzero
  omega

theorem adaptive_attainment (mode : Sampling) (k : ℕ) :
    ∀ bs : List Block, (∀ B ∈ bs, B.q ≤ cap mode) → ∀ s : ℕ,
      ∃ X : Experiment bs, fixedMarginal mode X ∧ admissible X ∧
        rejection k X 0 s 0 = bellman k bs s := by
  intro bs
  induction bs with
  | nil =>
    intro caps s
    refine ⟨.stop,True.intro,True.intro,?_⟩
    simp [rejection,bellman]
  | cons B bs ih =>
    intro caps s
    have capB : B.q ≤ cap mode := caps B (by simp)
    have capsTail : ∀ D ∈ bs, D.q ≤ cap mode := fun D hD => caps D (by simp [hD])
    choose next nextFixed nextAd nextValue using ih capsTail
    obtain ⟨P,mean,value⟩ := hull_count_law B (fun d => bellman k bs (s+d))
    let L := uniformCountPatterns mode B capB P
    let X : Experiment (B::bs) := .step B L (fun x => next (s+count B .wrongA x))
    have marg := uniform_count_patterns_marginal mode B capB P mean
    refine ⟨X,⟨marg,fun x => nextFixed _⟩,
      ⟨fixed_marginal_admissible mode B capB L marg,fun x => nextAd _⟩,?_⟩
    change (∑ x, L.mass x*rejection k (next (s+count B .wrongA x))
      (0+count B .truth x) (s+count B .wrongA x) (0+count B .wrongB x)) = _
    calc
      _ = ∑ x, L.mass x*bellman k bs (s+count B .wrongA x) := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases zero : L.mass x = 0
        · simp [zero]
        · obtain ⟨ht,hb⟩ := uniform_count_patterns_bad_support mode B capB P x zero
          rw [ht,hb,Nat.add_zero,nextValue]
      _ = ∑ d : Fin (B.b+1), P.mass d*bellman k bs (s+d) :=
        uniform_count_patterns_counts mode B capB P (fun t a b => bellman k bs (s+a))
      _ = _ := value

end DependentQuartets
