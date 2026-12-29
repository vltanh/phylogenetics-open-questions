module

public import MeanTails
public import GeneGraph
public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoiningRobustness
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace NJst
open Finset MeasureTheory ProbabilityTheory Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open scoped ProbabilityTheory BigOperators

/-- A quartet with two limbs on either side of an isolated edge in an
additive dissimilarity. Only the four distances used in the contrast enter. -/
structure Isolates {X : Type*} (d : X→X→ℝ) (w : ℝ) where
  a : X
  b : X
  c : X
  e : X
  distinct : [a,b,c,e].Nodup
  la : ℝ
  lb : ℝ
  lc : ℝ
  le : ℝ
  ab : d a b=la+lb
  ce : d c e=lc+le
  ac : d a c=la+w+lc
  be : d b e=lb+w+le

def contrast {X : Type*} (d : X→X→ℝ) (a b c e : X) :=
  (d a c + d b e - d a b - d c e)/2

theorem Isolates.contrast_eq {X : Type*} {d : X→X→ℝ} {w : ℝ} (q : Isolates d w) :
    contrast d q.a q.b q.c q.e=w := by simp [contrast,q.ac,q.be,q.ab,q.ce]; ring

/-- The population identities separate the species-tree representation from
the concentration argument. The signed bridge comparison is Sun's
marked-lineage cancellation, expressed in ordinary graph-distance units. -/
structure Population {X V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ι : X→V) (w : Sym2 V→ℝ) (d : X→X→ℝ) (f : ℝ) : Prop where
  binary : IsBinaryPhylogeneticTree G ι
  positive : ∀e∈G.edgeSet, 0<w e
  additive : ∀i j (p : G.Walk (ι i) (ι j)), p.IsPath → d i j=(p.edges.map w).sum
  resolved : ∀a b, G.Adj a b → a∉Set.range ι → b∉Set.range ι →
    ∃ q : Isolates d (w s(a,b)), 1-Real.exp (-f)≤contrast d q.a q.b q.c q.e

theorem Population.internal_bound {X V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ι : X→V} {w : Sym2 V→ℝ} {d : X→X→ℝ} {f : ℝ} (H : Population G ι w d f) :
    ∀a b, G.Adj a b → a∉Set.range ι → b∉Set.range ι → 1-Real.exp (-f) ≤ w s(a,b) := by
  intro a b ab ha hb
  obtain ⟨q,h⟩ := H.resolved a b ab ha hb
  rwa [q.contrast_eq] at h

def samples {X V Ω : Type*} [Fintype V] {m : ℕ} (gene : Fin m→Ω→GeneTree X V)
    (ω : Ω) (x y : X) : ℝ := empirical (fun j ξ => (gene j ξ).distance x y) ω

/-- A completed run is wrong precisely when some claimed internal split
differs. This failure event includes every possible minimizing tie choice. -/
def failed {X V : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph V) (ι : X→V)
    (D : X→X→ℝ) : Prop := ∃ S Dc C, NJRun D S Dc C ∧ S.card≤3 ∧ ∃ A,
    ¬((A∈C ∨ univ\A∈C) ↔ ∃ a b, G.Adj a b ∧ a∉Set.range ι ∧ b∉Set.range ι ∧
      ∀x, x∈A ↔ (G.deleteEdges {s(a,b)}).Reachable (ι x) a)

theorem fail_requires_error {X V W Ω : Type*} [Fintype X] [LinearOrder X] [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X→V} {w : Sym2 V→ℝ} {d : X→X→ℝ} {f : ℝ}
    (pop : Population G ι w d f) {m : ℕ} (gene : Fin m→Ω→GeneTree X W)
    (symm : ∀x y,d x y=d y x) (ω : Ω) (bad : failed G ι (samples gene ω)) :
    ∃ p : X×X, p.1<p.2 ∧ (1-Real.exp (-f))/2 ≤ |samples gene ω p.1 p.2-d p.1 p.2| := by
  have ds (x y : X) : samples gene ω x y=samples gene ω y x := by
    unfold samples empirical; simp only [GeneTree.distance_symm (i:=x) (j:=y)]
  have dz (x : X) : samples gene ω x x=0 := by simp [samples,empirical]
  by_contra! h
  obtain ⟨S,Dc,C,run,stopped,A,wrong⟩ := bad
  apply wrong
  apply njRun_splits_of_abs_sub_lt pop.binary pop.positive pop.additive pop.internal_bound ds dz _ run stopped A
  intro x y ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact h (x,y) lt
  · rw [ds x y,symm x y]; exact h (y,x) gt

/-- Failure probability of neighbor joining on arithmetic means of actual
gene-tree graph distances. Taxon pairs within a gene need no independence. -/
theorem njst_failure_bound {X V W Ω : Type*} [Fintype X] [LinearOrder X] [Fintype V] [Fintype W]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X→V} {w : Sym2 V→ℝ} {d : X→X→ℝ} {f : ℝ}
    (pop : Population G ι w d f) (hf : 0<f) (n : 4≤Fintype.card X) {m : ℕ} (hm : 0<m)
    (gene : Fin m→Ω→GeneTree X W)
    (ind : ∀ x y, iIndepFun (fun j ω => (gene j ω).distance x y) μ)
    (meas : ∀ j x y, Measurable (fun ω => (gene j ω).distance x y))
    (mean : ∀ j x y, ∫ω, (gene j ω).distance x y ∂μ=d x y) :
    μ.real {ω | failed G ι (samples gene ω)} ≤
      (Finset.univ.filter (fun p : X×X => p.1<p.2)).card *
      (2*Real.exp (-(m:ℝ)*(1-Real.exp (-f))^2/(2*((Fintype.card X:ℝ)-3)^2))) := by
  let E (p : X×X) := {ω | (1-Real.exp (-f))/2 ≤ |samples gene ω p.1 p.2-d p.1 p.2|}
  let P := Finset.univ.filter (fun p : X×X => p.1<p.2)
  have sym (x y : X) : d x y = d y x := by
    let j : Fin m := ⟨0,hm⟩
    rw [←mean j x y,←mean j y x]
    simp only [GeneTree.distance_symm (i:=x) (j:=y)]
  have incl : {ω | failed G ι (samples gene ω)} ⊆ ⋃p∈P,E p := by
    intro ω bad; obtain ⟨p,lt,h⟩ := fail_requires_error pop gene sym ω bad
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨by simpa [P] using lt,h⟩⟩
  apply (measureReal_mono (μ:=μ) incl (measure_ne_top μ _)).trans
  apply pair_union
  intro p hp
  have lt : p.1<p.2 := (Finset.mem_filter.mp hp).2
  have nr : (4:ℝ)≤Fintype.card X := by exact_mod_cast n
  have bound := bounded_mean hm (fun j ω => (gene j ω).distance p.1 p.2)
    (a:=2) (b:=(Fintype.card X:ℝ)-1) (d:=d p.1 p.2) (τ:=(1-Real.exp (-f))/2) (by linarith)
    (by have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hf); linarith)
    (ind _ _) (fun j => meas j _ _) (fun j => Filter.Eventually.of_forall (fun ω => (gene j ω).distance_range n lt.ne))
    (fun j => mean j _ _)
  have ex : -2*(m:ℝ)*((1-Real.exp (-f))/2)^2/((Fintype.card X:ℝ)-1-2)^2 =
      -(m:ℝ)*(1-Real.exp (-f))^2/(2*((Fintype.card X:ℝ)-3)^2) := by
    rw [show (Fintype.card X:ℝ)-1-2=(Fintype.card X:ℝ)-3 by ring]
    field_simp [show (Fintype.card X:ℝ)-3≠0 by linarith]
  rw [ex] at bound
  exact bound

end NJst
