module

public import HammingPartitions.Decision

@[expose] public noncomputable section

namespace HammingPartitions

open Classical Matrix

/-- The standard simplex of finite probability laws is compact in coordinates. -/
private lemma compact_laws (I : Type) [Fintype I] :
    IsCompact {p : I → ℝ | law p} := by
  have h : IsCompact (Set.range (fun t : Convexity.StdSimplex ℝ I => (t.weights : I → ℝ))) :=
    isCompact_range (continuous_pi (fun i => Convexity.StdSimplex.continuous_weights_apply ℝ i))
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext p
  simp [law]

private lemma convex_laws (I : Type) [Fintype I] :
    Convex ℝ {p : I → ℝ | law p} := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

private lemma pure_law {I : Type} [Fintype I] (i : I) :
    law (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = i <;> simp [h]

private lemma laws_nonempty (I : Type) [Fintype I] [Nonempty I] :
    {p : I → ℝ | law p}.Nonempty :=
  ⟨_, pure_law (Classical.arbitrary I)⟩

/-- Finitely many closed payoff constraints already have empty intersection
inside the rule simplex. -/
private lemma finite_obstruction {Θ J : Type} [Fintype J]
    (T : Θ → J → ℝ) (s : ℝ)
    (h : ¬ ∃ d : J → ℝ, law d ∧ ∀ θ, s ≤ ∑ j, d j * T θ j) :
    ∃ S : Finset Θ, ∀ d : J → ℝ, law d → ∃ i : S, (∑ j, d j * T i j) < s := by
  let C := fun θ => {d : J → ℝ | s ≤ ∑ j, d j * T θ j}
  have closed (θ) : IsClosed (C θ) := isClosed_le continuous_const (by fun_prop)
  have hd : Disjoint {d : J → ℝ | law d} (⋂ θ, C θ) := by
    exact Set.disjoint_left.mpr fun d h₁ h₂ => h ⟨d, h₁, Set.mem_iInter.mp h₂⟩
  obtain ⟨S, hS⟩ := (compact_laws J).elim_finite_subfamily_closed C closed hd
  refine ⟨S, fun d hd => ?_⟩
  by_contra! hfail
  exact hS.notMem_of_mem_left hd (Set.mem_iInter₂.mpr fun θ hθ => hfail ⟨θ, hθ⟩)

/-- A saddle point of the finite matrix game bounds every pure rule by
the mixed rule's payoff against any one parameter. -/
private lemma finite_saddle {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (T : Matrix I J ℝ) :
    ∃ π : I → ℝ, law π ∧ ∃ d : J → ℝ, law d ∧
      ∀ i j, (∑ a, π a * T a j) ≤ ∑ b, d b * T i b := by
  let L (d : J → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip (T *ᵥ d)
  let R (π : I → ℝ) : (J → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ π).comp T.mulVecLin
  obtain ⟨π, hπ, d, hd, hs⟩ :=
    Sion.exists_isSaddlePointOn (f := fun π d => π ⬝ᵥ (T *ᵥ d))
      (laws_nonempty I) (convex_laws I) (compact_laws I)
      (fun d _ => (L d).continuous_of_finiteDimensional.continuousOn.lowerSemicontinuousOn)
      (fun d _ => ((L d).convexOn (convex_laws I)).quasiconvexOn)
      (convex_laws J) (laws_nonempty J) (compact_laws J)
      (fun π _ => (R π).continuous_of_finiteDimensional.continuousOn.upperSemicontinuousOn)
      (fun π _ => ((R π).concaveOn (convex_laws J)).quasiconcaveOn)
  refine ⟨π, hπ, d, hd, fun i j => ?_⟩
  have h := hs _ (pure_law i) _ (pure_law j)
  dsimp only at h
  rw [mulVec_single_one, single_dotProduct, one_mul] at h
  simpa only [mulVec, dotProduct, Matrix.col_apply, mul_comm] using h

/-- If no mixed rule guarantees the target payoff, some finite prior gives
every deterministic rule a strictly smaller expected payoff. Paper `lem:product`. -/
theorem hard_prior {Θ X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (G : Θ → X → A → ℝ) (s : ℝ) (h : ¬ guarantee G s) :
    ∃ S : Finset Θ, ∃ π : S → ℝ, law π ∧
      ∀ g : X → A, (∑ θ : S, π θ * ∑ x, G θ x (g x)) < s := by
  let T (θ : Θ) (g : X → A) := ∑ x, G θ x (g x)
  obtain ⟨S, hS⟩ := finite_obstruction T s h
  obtain ⟨d₀, hd₀⟩ := laws_nonempty (X → A)
  obtain ⟨i₀, _⟩ := hS d₀ hd₀
  have : Nonempty S := ⟨i₀⟩
  let M : Matrix S (X → A) ℝ := fun i g => T i g
  obtain ⟨π, hπ, d, hd, hpay⟩ := finite_saddle M
  obtain ⟨i, hi⟩ := hS d hd
  exact ⟨S, π, hπ, fun g => lt_of_le_of_lt (hpay i g) hi⟩

end HammingPartitions
