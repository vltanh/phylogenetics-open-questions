import ShrinkingEdge.PhyloDefs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

@[fun_prop] private theorem continuous_kernel (r : ℕ) (i j : Fin r) :
    Continuous (fun x : ℝ => kernel r x i j) := by
  by_cases hij : i = j <;> simp only [kernel, hij, ite_true, ite_false] <;> fun_prop

theorem ml_quartet_exists (r : ℕ) (c₀ : Pattern r → ℕ) :
    ∃ f : QuartetFit, IsMLQuartet r c₀ f := by
  classical
  let Edge := Set.Icc (0 : ℝ) 1
  let Θ := Fin 3 × (Fin 5 → Edge)
  let score : Θ → ℝ := fun z => likelihood c₀
    (topologyLaw r z.1 (z.2 0) (z.2 1) (z.2 2) (z.2 3) (z.2 4))
  have hcont : Continuous score := by
    apply continuous_prod_of_discrete_left.mpr
    intro τ
    dsimp [score]
    unfold likelihood topologyLaw
    split_ifs
    all_goals
      unfold quartetLaw hiddenLaw tensor4
      fun_prop
  let zeroEdge : Edge := ⟨0, by norm_num [Edge]⟩
  let seed : Θ := (0, fun _ => zeroEdge)
  obtain ⟨z, _, hz⟩ := (isCompact_univ : IsCompact (Set.univ : Set Θ)).exists_isMaxOn
    ⟨seed, Set.mem_univ seed⟩ hcont.continuousOn
  let f : QuartetFit := ⟨z.1, z.2 0, z.2 1, z.2 2, z.2 3, z.2 4⟩
  refine ⟨f, ?_, ?_⟩
  · exact ⟨(z.2 0).property, (z.2 1).property, (z.2 2).property,
      (z.2 3).property, (z.2 4).property⟩
  · intro τ a b y c d h
    let θ : Fin 5 → Edge := ![⟨a,h.1⟩, ⟨b,h.2.1⟩, ⟨y,h.2.2.1⟩,
      ⟨c,h.2.2.2.1⟩, ⟨d,h.2.2.2.2⟩]
    have hh := hz (Set.mem_univ (τ, θ))
    simpa [score, f, fittedLaw, θ] using hh

end
end ShrinkingEdge
