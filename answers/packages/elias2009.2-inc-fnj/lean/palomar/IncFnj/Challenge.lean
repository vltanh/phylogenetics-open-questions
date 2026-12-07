import IncFnj.Defs

namespace IncFnj

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

theorem clique_fits {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q f : ℝ} {a : Clade n}
    (hgood : Good trueD obs q f) (hclique : Clique obs q a) :
    Fits trueD obs f a := by
  sorry

theorem clique_square_bound {n : ℕ} (groups : Finset (Clade n))
    (hpartition : IsPartition groups) :
    (∑ a ∈ groups, a.card ^ 2) ≤ n ^ 2 := by
  sorry

theorem unrestricted_clique_recovery {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (obs : Observed n) (q0 f : ℝ)
    (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD obs q0 f)
    (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0)
    (hgood : Good trueD obs (8 * q0) f)
    (hcliques : ∀ a ∈ groups, Clique obs (8 * q0) a) :
    assemble solver obs q0 groups = target := by
  sorry

theorem smaller_threshold {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {q r f : ℝ} (hqr : q ≤ r) (hgood : Good trueD obs r f) :
    Good trueD obs q f := by
  sorry

theorem projected_threshold_connected {V : Type} {n : ℕ} (dist : V → V → ℝ)
    (adj : V → V → Prop) (leaf : Fin n → V) (project : V → Fin n) (radius g : ℝ)
    (connected : ∀ u v, Relation.ReflTransGen adj u v)
    (projectsLeaf : ∀ x, project (leaf x) = x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (close : ∀ v, dist (leaf (project v)) v ≤ radius ∧ dist v (leaf (project v)) ≤ radius)
    (edgeLen : ∀ u v, adj u v → dist u v ≤ g) :
    ∀ a b, Relation.ReflTransGen (fun i j => dist (leaf i) (leaf j) ≤ 2 * radius + g) a b := by
  sorry

theorem estimated_threshold_connected {n : ℕ} {trueD : Metric n} {obs : Observed n}
    {w r f : ℝ} (wr : w ≤ r) (good : Good trueD obs r f)
    (connected : ∀ a b, Relation.ReflTransGen (fun x y => trueD x y ≤ w) a b) :
    ∀ a b, Relation.ReflTransGen (Short obs (w + f / 2)) a b := by
  sorry

theorem jc_pair_error (D s r f : ℝ) (hf : 0 < f)
    (hcorrelation : |JCDecay D - s| < JCMargin r f)
    (hshort : D ≤ r ∨ ∃ z : ℝ, JCDistance s = some z ∧ z ≤ r) :
    ∃ z : ℝ, JCDistance s = some z ∧ |D - z| < f / 2 := by
  sorry

theorem jc_budget_tail (n m : ℕ) (r f delta : ℝ) (hn : 3 ≤ n)
    (hf : 0 < f) (hd0 : 0 < delta) (_hd1 : delta < 1)
    (hsample : JCBudget n r f delta ≤ (m : ℝ)) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.exp (-(9 : ℝ) * m * JCMargin r f ^ 2 / 8) ≤ delta := by
  sorry

theorem recovery_on_jc_correlation_event {n : ℕ} (solver : Components n)
    (target : Topology n) (trueD : Metric n) (corr : Metric n)
    (q0 r f : ℝ) (groups : Finset (Clade n))
    (hsolver : CorrectOn solver target trueD
      (fun a b => JCDistance (corr a b)) q0 f)
    (hf : 0 < f) (hpartition : IsPartition groups) (hthreshold : f / 2 ≤ q0) (hr : 8 * q0 ≤ r)
    (hcliques : ∀ a ∈ groups, Clique (fun x y => JCDistance (corr x y)) (8 * q0) a)
    (hcorrelation : ∀ a b : Fin n, a ≠ b → |JCDecay (trueD a b) - corr a b| < JCMargin r f) :
    assemble solver (fun a b => JCDistance (corr a b)) q0 groups = target := by
  sorry

theorem jc_mismatch_correlation_tail {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    (D η : ℝ) (hη : 0 ≤ η) (X : Fin m → Ω → ℝ)
    (independent : iIndepFun X μ) (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = 3 / 4 * (1 - JCDecay D)) :
    μ.real {ω | η ≤ |JCDecay D - estimatedCorrelation X ω|} ≤
      2 * Real.exp (-(9 : ℝ) * m * η ^ 2 / 8) := by
  sorry

theorem jc_uniform_correlation_event {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m)
    (D : LeafPair n → ℝ) (r f δ : ℝ) (hf : 0 < f) (hd0 : 0 < δ) (hd1 : δ < 1)
    (budget : JCBudget n r f δ ≤ (m : ℝ)) (X : LeafPair n → Fin m → Ω → ℝ)
    (independent : ∀ p, iIndepFun (X p) μ)
    (measurable : ∀ p i, AEMeasurable (X p i) μ)
    (bounded : ∀ p i, ∀ᵐ ω ∂μ, X p i ω ∈ Set.Icc (0 : ℝ) 1)
    (mean : ∀ p i, ∫ ω, X p i ω ∂μ = 3 / 4 * (1 - JCDecay (D p))) :
    μ.real {ω | ∃ p, JCMargin r f ≤ |JCDecay (D p) - estimatedCorrelation (X p) ω|} ≤ δ := by
  sorry

end IncFnj
