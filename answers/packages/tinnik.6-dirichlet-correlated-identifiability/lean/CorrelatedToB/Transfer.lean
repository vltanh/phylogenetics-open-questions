module

public import CorrelatedToB.Vary
public import CorrelatedToB.Detection

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}
  {θ : MetricData E} {ρ : V → ℝ} {v : V}

theorem linear_step (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : 0 ≤ ρ v)
    (b : Finset (Finset X) → ℝ) (d : ℝ)
    (h : ∀ μ, N.IsMetric μ →
      ∑ G, localDist N μ (Function.update ρ v 0) G * b G = d) :
    ∑ G, localDist N θ ρ G * b G = d := by
  by_cases hv : 2 ≤ N.graph.indegree v
  · have hn : v ≠ N.root := fun h => absurd (h ▸ hv) (by rw [hN.root_indegree]; decide)
    obtain ⟨e,f,hne,hp⟩ := parent_pair hN hb hv
    let i : {u // N.graph.target u = v} := ⟨e,mem_arcsInto.mp (by simp [hp])⟩
    let γ := fun u : {u // N.graph.target u = v} => θ.inheritance u.val
    refine transform_unique (f := fun t =>
      ∑ G, localDist N (vary N θ v e t) (Function.update ρ v 0) G * b G)
      ?_ (moment_const (ρ v) γ i d) (fun _ ht => h _ (vary_metric hθ hne hp ht))
    refine transform_sum fun G => transform_mul ?_ (b G)
    unfold localDist
    refine transform_sum fun bot => transform_sum fun top => ?_
    exact transform_mul (transform_history hN hθ hn hr i hp bot top) _
  have he (G) : localDist N θ ρ G = localDist N θ (Function.update ρ v 0) G := by
    unfold localDist localHistory
    refine sum_congr rfl fun bot _ => sum_congr rfl fun top _ => ?_
    refine congrArg (· * _) (congrArg (· * _) (prod_congr rfl fun u hu => ?_))
    by_cases he : u = v
    · subst u
      rw [Function.update_self]
      exact (unary_zero hN hθ (mem_erase.mp hu).1 hv hr _ _).symm
    rw [Function.update_of_ne he]
  simp_rw [he]
  exact h θ hθ

/-- `thm:transfer` Linear identities valid at independent inheritance persist for every admissible correlation vector. -/
theorem linear_transfer (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (b : Finset (Finset X) → ℝ) (d : ℝ)
    (h : ∀ μ, N.IsMetric μ → ∑ G, geneTreeDist N μ 0 G * b G = d)
    (hθ : N.IsMetric θ) (hr : ∀ v, 0 ≤ ρ v) :
    ∑ G, localDist N θ ρ G * b G = d := by
  suffices aux : ∀ S : Finset V, ∀ r : V → ℝ, (∀ v, 0 ≤ r v) → (∀ v ∉ S, r v = 0) →
      ∀ μ, N.IsMetric μ → ∑ G, localDist N μ r G * b G = d from
    aux univ ρ hr (by simp) θ hθ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro r _ he μ hμ
    rw [show r = fun _ => 0 from funext fun v => he _ (notMem_empty v)]
    exact h μ hμ
  | @insert v S _ ih =>
    intro r hr' he μ hμ
    apply linear_step hN hb hμ (hr' v)
    refine ih _ ?_ ?_
    · intro w
      by_cases hw : w = v
      · simp [hw]
      rw [Function.update_of_ne hw]
      exact hr' _
    intro w hw
    by_cases hv : w = v
    · simp [hv]
    rw [Function.update_of_ne hv,he w (by simp [hv,hw])]

/-- `cor:vector` The distribution of rooted trees has unit mass. -/
theorem local_total [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) :
    ∑ G, localDist N θ ρ G = 1 := by
  have h := linear_transfer hN hb (fun _ => 1) 1
    (fun μ hμ => by simpa using sum_geneTreeDist hN hμ ⟨le_rfl,zero_le_one⟩)
    hθ (fun v => (hr v).1)
  simpa using h

/-- `cor:vector` Alternative quartet factors agree on a cut under vertex dependent correlation. -/
theorem local_symmetry (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hθ : N.IsMetric θ) (hr : inRange ρ) (s : QuartetTree X) (hs : InducedCutSplit N s)
    (r : QuartetTree X) (hr' : r ∈ s.alternatives)
    (t : QuartetTree X) (ht : t ∈ s.alternatives) :
    localCF N ρ θ r = localCF N ρ θ t := by
  let b := fun G => (if Displays (unroot G) r then (1 : ℝ) else 0) -
    (if Displays (unroot G) t then 1 else 0)
  have lin (w : Finset (Finset X) → ℝ) : ∑ G, w G * b G = 0 ↔
      displayCF w unroot r = displayCF w unroot t := by
    simp only [b,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sub_eq_zero,displayCF]
  exact (lin _).mp (linear_transfer hN hb b 0
    (fun μ hμ => (lin _).mpr (cut_alternatives hN hμ ⟨le_rfl,zero_le_one⟩ s hs r hr' t ht))
    hθ (fun v => (hr v).1))

/-- `cor:vector` At a deterministic choice the correlation vector disappears. -/
theorem local_corner (N : RootedNetwork V E X) (θ : MetricData E) (hr : inRange ρ)
    (c : N.ParentChoice) :
    localCF N ρ (N.choiceMetric θ c) = nmscCF N (N.choiceMetric θ c) 0 := by
  suffices hh : localDist N (N.choiceMetric θ c) ρ = geneTreeDist N (N.choiceMetric θ c) 0 by
    unfold localCF
    rw [hh]
    rfl
  funext G
  unfold localDist localHistory geneTreeDist historyWeight
  refine sum_congr rfl fun bot _ => sum_congr rfl fun top _ => ?_
  refine congrArg (· * _) (congrArg (· * _) (prod_congr rfl fun v hv => ?_))
  let u : {w // w ≠ N.root} := ⟨v,(mem_erase.mp hv).1⟩
  exact (allocationFactor_choiceMetric (hr v).1 θ c u _ _).trans
    (allocationFactor_choiceMetric le_rfl θ c u _ _).symm

/-- `cor:vector` Vertex dependent factors satisfy the sufficient properties. -/
theorem vector_family (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hr : inRange ρ) :
    Family N (localCF N ρ) := by
  refine ⟨?_,fun _ hθ => local_symmetry hN hb hθ hr,?_⟩
  · intro d s
    have hl (i : E) : AnalyticOnNhd ℝ (fun x : (E → ℝ) × (E → ℝ) => x.1 i) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ))).analyticOnNhd _
    unfold localCF displayCF
    refine Finset.analyticOnNhd_fun_sum _ fun G _ => ?_
    by_cases h : Displays (unroot G) s
    · simp only [h, ↓reduceIte,localDist,localHistory]
      refine Finset.analyticOnNhd_fun_sum _ fun bot _ =>
        Finset.analyticOnNhd_fun_sum _ fun top _ => ?_
      exact ((Finset.analyticOnNhd_fun_prod _ fun v _ => analyticOnNhd_allocationFactor N
        (ρ v) (analyticOnNhd_coordMetric_inheritance N d) _ v bot).mul
          (Finset.analyticOnNhd_fun_prod _ fun i _ =>
            analyticOnNhd_kingmanTransition (hl i) _ _)).mul analyticOnNhd_const
    simp only [h, ↓reduceIte]
    exact analyticOnNhd_const
  intro θ hℓ c s hs r h
  rw [local_corner _ _ hr]
  exact (coalescent_family hN 0 ⟨le_rfl,zero_le_one⟩).corner θ hℓ c s hs r h

end CorrelatedToB
