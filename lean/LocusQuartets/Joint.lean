module

public import LocusQuartets.JointRows

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open MeasureTheory Six Filter Topology

/-- The first coordinate covers transversals. The others cover
quartets meeting a single cherry in full or both cherries in full. -/
abbrev Record := Option Bool → Vector

def combine (x y z : Vector) : Record
  | none => x
  | some false => y
  | some true => z

def toWeights (r : Record) : Weights Taxon :=
  fun A C => r (key A C).1 (key A C).2

theorem symmetric (r : Record) (A C : Set Taxon) : toWeights r A C = toWeights r C A := by
  have h : key A C = key C A := by
    unfold key code
    congr 1
    · funext i
      exact Bool.or_comm _ _
    · funext i j
      exact Bool.or_comm _ _
  simp only [toWeights,h]

variable (p : Rates) (agg : Bool) (t : ℝ) (ht : 0 < t)

def input (c : Option Bool) (k : ℕ) : Species.Draw Vector :=
  (vectors_law p agg t ht c k).2.choose

def joint (k : ℕ) : Species.Draw Record :=
  (input p agg t ht none k).bind fun x =>
    (input p agg t ht (some false) k).bind fun y =>
      (input p agg t ht (some true) k).map (combine x y)

theorem conditional (c : Option Bool) (k : ℕ) (F : Vector → ℝ) :
    proposals (p.load t) k * (joint p agg t ht k).mean (fun r => F (r c)) =
      vectors p agg t c k F := by
  have he : vectors p agg t c k F = proposals (p.load t) k * (input p agg t ht c k).mean F := by
    simpa only [input,norm] using (vectors_law p agg t ht c k).2.choose_spec F
  rw [he]
  cases c with
  | none => simp only [joint,Species.Draw.mean_bind,Species.Draw.mean_map,combine,
      Species.Draw.mean_const]
  | some b =>
    cases b <;> simp only [joint,Species.Draw.mean_bind,Species.Draw.mean_map,combine,
      Species.Draw.mean_const]

def value (g : Frame Taxon) (r : Record) :=
  g.weight (toWeights r) - (Frame.cross g).weight (toWeights r)

theorem joint_test {B : Six.Tree} (hb : TrueTree B)
    {g : Frame Taxon} (hg : pairs.Faces g) (k : ℕ) (f : ℝ → ℝ) :
    proposals (p.load t) k * (joint p agg t ht k).mean (fun r => f (value g r)) =
      p.stratum t agg (pairs.view B g) silent f k := by
  have hc (r) : value g r = toWeights r {g.x,g.y} {g.z,g.w} -
      toWeights r {g.x,g.z} {g.y,g.w} := rfl
  by_cases hw : pairs.Whole g
  · obtain ⟨ha,j,hj,hd⟩ := whole hg hw
    simp only [hc,toWeights,ha,hd,Pairs.view,ite_eq_left hw]
    exact (conditional p agg t ht (some (pairs.two g)) k (compare .xy j f)).trans
      (sister_row p agg t _ hj k f)
  · obtain ⟨i,j,hij,he,ha,hd⟩ := transversal hb hg hw
    simp only [hc,toWeights,ha,hd,Pairs.view,ite_eq_right hw,he]
    exact (conditional p agg t ht none k (compare i j f)).trans (trans_row p agg t hij k f)

include ht in
/-- The hypotheses on the whole stochastic sample are simultaneously
satisfiable, including the consistency of reordering a species quartet.
The construction uses the same proposal count for every quartet. -/
theorem realization {B : Six.Tree} (hb : TrueTree B) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → Weights Taxon), p.Observations agg pairs B t μ W ∧
        ∀ i ω A C, W i ω A C = W i ω C A := by
  let d := joint p agg t ht
  let _ : MeasurableSpace (Space d) := ⊤
  let _ : DiscreteMeasurableSpace (Space d) := ⟨fun _ => trivial⟩
  let μ := sample d (p.load t)
  let _ : IsProbabilityMeasure μ := probability d _ (p.load_pos ht).le
  let Y (u : Space d) := toWeights (readout d u)
  refine ⟨ℕ → Space d,inferInstance,Measure.infinitePi (fun _ : ℕ => μ),
    inferInstance,fun i ω => Y (ω i),?_,fun _ _ => symmetric _⟩
  refine p.observations_product _ _ _ _ μ Y Sigma.fst (fun _ _ => MeasurableSet.of_discrete)
    (fun _ _ _ _ => MeasurableSet.of_discrete) ?_
  intro f hf
  refine ⟨silent,fun k A _ => ?_⟩
  exact (marginal d _ (p.load_pos ht).le k (value f) A).trans
    (joint_test p agg t ht hb hf k (A.indicator 1))

theorem wrong_optimum (h : p.u = 0) :
    ∃ B T : Six.Tree, TrueTree B ∧ FalseTree T ∧ T ≠ B ∧
      ∀ᶠ t in 𝓝[>] 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω)
        (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (W : ℕ → Ω → Weights Taxon),
        p.Observations agg pairs B t μ W ∧ (∀ i ω A C, W i ω A C = W i ω C A) ∧
        Selects μ W (fun U => U = T) := by
  obtain ⟨B,T,hb,hu,hne,hp⟩ := counterexample p h
  refine ⟨B,T,hb,hu,hne,?_⟩
  filter_upwards [hp agg,time_pos] with t hc ht
  obtain ⟨Ω,M,μ,I,W,ho,hs⟩ := realization p agg t ht hb
  exact ⟨Ω,M,μ,I,W,ho,hs,hc Ω μ W ho⟩

end LocusQuartets.Coupling
