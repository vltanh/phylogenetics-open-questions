import Mathlib

-- BEGIN SHARED DEFINITIONS

/-! Canonical definitions for the source-reviewed, uncompiled UMDC draft. -/
namespace UMDCBias

open scoped BigOperators Topology

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree
variable {α : Type*} [DecidableEq α]

def taxa : Tree α → Finset α
  | .leaf a => {a}
  | .node l r => l.taxa ∪ r.taxa

def clades : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node l r => insert (l.taxa ∪ r.taxa) (l.clades ∪ r.clades)

def tips : Tree α → ℕ
  | .leaf _ => 1
  | .node l r => l.tips + r.tips

def height : Tree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

def Valid : Tree α → Prop
  | .leaf _ => True
  | .node l r => l.Valid ∧ r.Valid ∧ Disjoint l.taxa r.taxa

/-- Number of maximal all-C descendant components: the lineages leaving C. -/
def lineages (C : Finset α) : Tree α → ℕ
  | .leaf a => if a ∈ C then 1 else 0
  | .node l r => if l.taxa ∪ r.taxa ⊆ C then 1
      else lineages C l + lineages C r

/-- Rooted extra-lineage cost. The full-root term is zero on complete trees;
    singleton species edges also contribute zero. -/
def dc (g : Tree α) : Tree α → ℕ
  | .leaf _ => 0
  | .node l r => dc g l + dc g r + (lineages (l.taxa ∪ r.taxa) g - 1)

/-- Literal root placements on the attachment edge of t and every edge inside t.
    The second argument is the component on the other side of the attachment. -/
def placements : Tree α → Tree α → Finset (Tree α)
  | .leaf a, out => {.node (.leaf a) out}
  | .node l r, out => insert (.node (.node l r) out)
      (placements l (.node r out) ∪ placements r (.node l out))

/-- All edge rootings after suppressing the input's degree-two root.
    The attachment rooting is deliberately allowed. -/
def rootings : Tree α → Finset (Tree α)
  | .leaf a => {.leaf a}
  | .node l r => placements l r ∪ placements r l

lemma rootings_nonempty (g : Tree α) : (rootings g).Nonempty := by
  cases g with
  | leaf a => simp [rootings]
  | node l r =>
      refine ⟨.node l r, Finset.mem_union_left _ ?_⟩
      cases l <;> simp [rootings, placements]

/-- UMDC minimizes the actual rooted extra-lineage cost over all gene edges. -/
def umdc (g s : Tree α) : ℕ :=
  (rootings g).inf' (rootings_nonempty g) (fun r => dc r s)

/-- Substitution of a rooted tree at each macro leaf. -/
def graft {β : Type*} (blocks : β → Tree α) : Tree β → Tree α
  | .leaf i => blocks i
  | .node l r => .node (graft blocks l) (graft blocks r)

/-- Sum of a value over macro leaves, with their multiplicities. -/
def sumLeaves {β : Type*} (f : β → ℕ) : Tree β → ℕ
  | .leaf i => f i
  | .node l r => sumLeaves f l + sumLeaves f r

end Tree

def Compatible {α : Type*} [DecidableEq α] (A C : Finset α) : Prop :=
  A ⊆ C ∨ C ⊆ A ∨ Disjoint A C

/-- Labels may be forgotten for the all-shape extraction theorem. -/
abbrev Shape := Tree Unit

/-- A pendant-clade quotient, allowing the immaterial interchange of children. -/
inductive Prunes : Shape → Shape → Prop where
  | collapse (s : Shape) : Prunes s (.leaf ())
  | node {l r a b : Shape} : Prunes l a → Prunes r b →
      Prunes (.node l r) (.node a b)
  | swap {s l r : Shape} : Prunes s (.node l r) → Prunes s (.node r l)

def caterpillar : ℕ → Shape
  | 0 => .leaf ()
  | n+1 => .node (caterpillar n) (.leaf ())

def balancedFive : Shape :=
  .node (.node (.node (.leaf ()) (.leaf ())) (.leaf ()))
    (.node (.leaf ()) (.leaf ()))

def coreC {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node (.node a b) c) d) e

def coreP {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node a b) (.node d e)) c

def coreB {α : Type*} (a b c d e : Tree α) : Tree α := .node (.node (.node a b) c) (.node d e)


/-- Canonical representatives of all fifteen unrooted five-taxon trees. -/
def fiveGene (j : Fin 15) : Tree (Fin 5) :=
  ![(.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.leaf 4)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 2)) (.leaf 4)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 1)) (.leaf 2)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 1)) (.leaf 3)),
    (.node (.node (.node (.node (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 0)) (.leaf 3)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 3)) (.leaf 0)) (.leaf 2)) (.leaf 4)),
    (.node (.node (.node (.node (.leaf 1) (.leaf 4)) (.leaf 0)) (.leaf 2)) (.leaf 3))][j]

def fiveC : Tree (Fin 5) := coreC (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)
def fiveP : Tree (Fin 5) := coreP (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)
def fiveB : Tree (Fin 5) := coreB (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 3) (.leaf 4)

def costC : Fin 15 → ℕ := ![0,1,1,1,2,2,3,3,2,3,3,2,1,3,3]
def costP : Fin 15 → ℕ := ![0,1,1,1,2,2,2,2,2,2,2,2,1,2,2]
def costB : Fin 15 → ℕ := ![0,2,2,1,3,3,4,4,3,4,4,3,1,4,4]

/-- Published MSC laws, with topology order fixed by `fiveGene`.
    The Kingman process-to-law identity is a cited background input. -/
def lawC (X Y Z : ℝ) : Fin 15 → ℝ :=
  let a := 1-2*X/3-2*Y/3+X*Y/3+X*Y^3/18+X*Y^3*Z^6/90
  let b := Y/3-X*Y/6-X*Y^3/9+X*Y^3*Z^6/90
  let c := Y/3-X*Y/6-X*Y^3/18-2*X*Y^3*Z^6/45
  let d := X/3-X*Y/3+X*Y^3/18+X*Y^3*Z^6/90
  let e := X*Y/6-X*Y^3/9+X*Y^3*Z^6/90
  let f := X*Y/6-X*Y^3/18-2*X*Y^3*Z^6/45
  let h := X*Y^3/18+X*Y^3*Z^6/90
  ![a,b,c,d,e,f,h,h,f,h,h,e,d,h,h]

def lawB (X Y Z : ℝ) : Fin 15 → ℝ :=
  let r := X*Y^3*Z/15
  let q := X*Y*Z*(5-3*Y^2)/30
  let p := q+Y*Z*(1-X)/3
  let c := X/3-X*Y*Z/3+r
  let a := 1-2*X/3-2*Y*Z/3+X*Y*Z/3+r
  ![a,p,p,c,q,q,r,r,q,r,r,q,c,r,r]

def gapC (X Y Z : ℝ) : ℝ := X*Y^3*(5+Z^6)/15
def gapB (X Y Z : ℝ) : ℝ := Y*Z*(2/3+X/3+X*Y^2/5)


inductive CoreKind where
  | caterpillar
  | balanced
  deriving DecidableEq

def trueCore : CoreKind → Tree (Fin 5)
  | .caterpillar => fiveC
  | .balanced => fiveB

def coreLaw : CoreKind → ℝ → ℝ → ℝ → Fin 15 → ℝ
  | .caterpillar => lawC
  | .balanced => lawB

def coreGap : CoreKind → ℝ → ℝ → ℝ → ℝ
  | .caterpillar => gapC
  | .balanced => gapB

def differenceBudget (kind : CoreKind) (n : ℕ) : ℝ :=
  match kind with
  | .caterpillar => 2*(n-2:ℕ)
  | .balanced => (n-2:ℕ)

def Distribution {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

def expectation {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * D ω

noncomputable def mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then p ω else 0

open MeasureTheory

/-- Rate of the first merger with n+3 entering Kingman lineages. -/
def CollapseRate (n : ℕ) : ℝ := ((n : ℝ)+3)*((n : ℝ)+2)/2

def CollapseCoeff (n : ℕ) : ℝ := 3*((n : ℝ)+1)/((n : ℝ)+3)

/-- Standard first-holding-time identities, without an assumed collapse bound. -/
structure CollapseRecurrence (f : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ n, Continuous (f n)
  base : ∀ t, 0 ≤ t → f 0 t = Real.exp (-t)
  step : ∀ n t, 0 ≤ t →
    f (n+1) t = Real.exp (-(CollapseRate n*t)) +
      ∫ s in 0..t, CollapseRate n * Real.exp (-(CollapseRate n*s)) * f n (t-s)

def enteringTail (f : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 1 then 0 else f (k-2) t

def rootSwap {α : Type*} : Tree α → Tree α
  | .leaf a => .leaf a
  | .node l r => .node r l

def coreScoreGap (kind : CoreKind) (j : Fin 15) : ℝ :=
  (Tree.umdc (fiveGene j) (trueCore kind):ℝ) - Tree.umdc (fiveGene j) fiveP

def scoreGap {α : Type*} [DecidableEq α] (kind : CoreKind)
    (S : Fin 5 → Tree α) (g : Tree α) : ℝ :=
  (Tree.umdc g (Tree.graft S (trueCore kind)):ℝ) - Tree.umdc g (Tree.graft S fiveP)

end UMDCBias
-- END SHARED DEFINITIONS

open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter
open UMDCBias UMDCBias.Tree

namespace UMDCBiasChallenge

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem Tree.root_rotation_nondecreasing (C : Finset α) (a b out : Tree α)
    (hout : ¬out.taxa ⊆ C) :
    lineages C (.node (.node a b) out) ≤
      lineages C (.node a (.node b out)) := by
  sorry

theorem Tree.common_clade_root_clamp {s t out r : Tree α}
    (hs : s.Valid) (hclade : t.taxa ∈ s.clades)
    (hdisjoint : Disjoint t.taxa out.taxa) (hr : r ∈ placements t out) :
    dc (.node t out) s ≤ dc r s := by
  sorry

theorem Tree.rooted_graft_cost {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (g s : Tree β) (vg : g.Valid) (cover : s.taxa ⊆ g.taxa) :
    dc (graft G g) (graft S s) = dc g s + sumLeaves (fun i => dc (G i) (S i)) s := by
  sorry

theorem Tree.umdc_graft [Fintype β] {G S : β → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (l r s : Tree β) (vg : (node l r).Valid)
    (fullg : (node l r).taxa = Finset.univ) (fulls : s.taxa = Finset.univ)
    (vgraft : (graft G (.node l r)).Valid) (vs : (graft S s).Valid) :
    umdc (graft G (.node l r)) (graft S s) =
      umdc (.node l r) s + sumLeaves (fun i => dc (G i) (S i)) s := by
  sorry

theorem all_shapes_at_least_six_have_bad_core (s : Shape) (hn : 6 ≤ s.tips) :
    Prunes s (caterpillar 4) ∨ Prunes s balancedFive := by
  sorry

theorem six_tip_core_threshold_sharp :
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      (caterpillar 4) ∧
    ¬Prunes (coreP (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()) (.leaf ()))
      balancedFive := by
  sorry

theorem five_cost_table (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveC = costC j ∧
    Tree.umdc (fiveGene j) fiveP = costP j ∧
    Tree.umdc (fiveGene j) fiveB = costB j := by
  sorry

theorem five_pointwise_dominance (j : Fin 15) :
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveC ∧
    Tree.umdc (fiveGene j) fiveP ≤ Tree.umdc (fiveGene j) fiveB := by
  sorry

theorem five_expected_gaps (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j * ((Tree.umdc (fiveGene j) fiveC:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapC X Y Z ∧
    (∑ j, lawB X Y Z j * ((Tree.umdc (fiveGene j) fiveB:ℝ) - Tree.umdc (fiveGene j) fiveP)) = gapB X Y Z := by
  sorry

theorem five_gaps_positive {X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    0 < gapC X Y Z ∧ 0 < gapB X Y Z := by
  sorry

theorem five_candidate_rooting : rootSwap fiveP ∈ Tree.rootings fiveC ∧
    rootSwap fiveP ∈ Tree.rootings fiveB := by
  sorry

theorem five_laws_normalize (X Y Z : ℝ) :
    (∑ j, lawC X Y Z j) = 1 ∧ (∑ j, lawB X Y Z j) = 1 := by
  sorry

theorem Tree.grafted_candidate_rooting (S : Fin 5 → Tree α) (kind : CoreKind) :
    graft S (rootSwap fiveP) ∈ rootings (graft S (trueCore kind)) := by
  sorry

theorem Tree.grafted_candidate_same_score (S : Fin 5 → Tree α) (g : Tree α) :
    umdc g (graft S (rootSwap fiveP)) = umdc g (graft S fiveP) := by
  sorry

theorem Tree.five_grafted_gaps {G S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (G i).taxa (G j).taxa))
    (same : ∀ i, (G i).taxa = (S i).taxa)
    (vG : ∀ i, (G i).Valid) (vS : ∀ i, (S i).Valid) (j : Fin 15) :
    ((umdc (graft G (fiveGene j)) (graft S fiveC):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costC j:ℤ) - costP j ∧
    ((umdc (graft G (fiveGene j)) (graft S fiveB):ℤ) -
      umdc (graft G (fiveGene j)) (graft S fiveP)) = (costB j:ℤ) - costP j := by
  sorry

theorem half_parameter_gaps : gapC (1/2) (1/2) (1/2) = 107/5120 ∧
    gapB (1/2) (1/2) (1/2) = 103/480 := by
  sorry

theorem Tree.full_umdc_budget {S : Fin 5 → Tree α}
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (kind : CoreKind) (g : Tree α) (vg : g.Valid)
    (hn : 2 ≤ (graft S fiveC).taxa.card) :
    |(umdc g (graft S (trueCore kind)):ℤ) - umdc g (graft S fiveP)| ≤
      match kind with
      | .caterpillar => 2*((graft S fiveC).taxa.card-2:ℕ)
      | .balanced => ((graft S fiveC).taxa.card-2:ℕ) := by
  sorry

theorem collapse_tail_bound {f : ℕ → ℝ → ℝ} (h : CollapseRecurrence f)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    f n t ≤ CollapseCoeff n * Real.exp (-t) := by
  sorry

theorem mixed_collapse_tail_uniform {α : Type*} [Fintype α] {f : ℕ → ℝ → ℝ}
    (h : CollapseRecurrence f) (weights : α → ℝ) (hw : Distribution weights)
    (count : α → ℕ) (maximum : ℕ) (hcount : ∀ a, count a ≤ maximum)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ a, weights a * enteringTail f (count a) t) ≤ 3 * Real.exp (-t) := by
  sorry

theorem isolation_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : Distribution p) (failure : ι → Ω → Prop) (T : ℝ)
    (tails : ∀ i, mass p (failure i) ≤ 3*Real.exp (-T)) :
    mass p (fun ω => ∃ i, failure i ω) ≤ 3*(Fintype.card ι:ℝ)*Real.exp (-T) := by
  sorry

theorem finite_mixture_gap {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (hp : Distribution p) (E : Ω → Prop) (index : Ω → ι)
    (law f : ι → ℝ) (D : Ω → ℝ) {δ B ε : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (gap : (∑ j, law j * f j) = δ)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) = mass p E * law j)
    (good : ∀ ω, E ω → D ω = f (index ω))
    (bad : ∀ ω, ¬E ω → -B ≤ D ω)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    δ - (δ+B)*ε ≤ expectation p D := by
  sorry

theorem grafted_expected_advantage {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (kind : CoreKind) (p : Ω → ℝ) (hp : Distribution p)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (vS : ∀ i, (S i).Valid) (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : Ω → Tree α) (vGene : ∀ ω, (gene ω).Valid)
    (E : Ω → Prop) (index : Ω → Fin 15) (inside : Ω → Fin 5 → Tree α)
    (good : ∀ ω, E ω → gene ω = Tree.graft (inside ω) (fiveGene (index ω)))
    (same : ∀ ω, E ω → ∀ i, (inside ω i).taxa = (S i).taxa)
    (valid : ∀ ω, E ω → ∀ i, (inside ω i).Valid)
    {X Y Z ε : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (cells : ∀ j, mass p (fun ω => E ω ∧ index ω = j) =
      mass p E * coreLaw kind X Y Z j)
    (failure : mass p (fun ω => ¬E ω) ≤ ε) :
    coreGap kind X Y Z -
      (coreGap kind X Y Z + differenceBudget kind (Tree.graft S fiveC).taxa.card)*ε ≤
      expectation p (fun ω => scoreGap kind S (gene ω)) := by
  sorry

theorem isolation_threshold {δ B r T ε : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : 0 < r) (hT : Real.log (6*r*(δ+B)/δ) ≤ T)
    (hε : ε ≤ 3*r*Real.exp (-T)) : δ/2 ≤ δ-(δ+B)*ε := by
  sorry

theorem sample_umdc_truth_probability_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : CoreKind)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : ℕ → Ω → Tree α) (valid : ∀ i ω, (gene i ω).Valid)
    {γ : ℝ} (hγ : 0 < γ)
    (square : ∀ i, MemLp (fun ω => scoreGap kind S (gene i ω)) 2 μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (means : ∀ i, γ ≤ ∫ ω, scoreGap kind S (gene i ω) ∂μ)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ)) ≤
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)} ≤
      ENNReal.ofReal ((differenceBudget kind (Tree.graft S fiveC).taxa.card)^2 / ((m:ℝ)*γ^2)) := by
  sorry

theorem iid_umdc_eventually_wrong {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) (kind : CoreKind) (S : Fin 5 → Tree α)
    (gene : ℕ → Ω → Tree α)
    (integrable : Integrable (fun ω => scoreGap kind S (gene 0 ω)) μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (identical : ∀ i, IdentDistrib (fun ω => scoreGap kind S (gene i ω))
      (fun ω => scoreGap kind S (gene 0 ω)) μ μ)
    (positive : 0 < ∫ ω, scoreGap kind S (gene 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)) <
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ) := by
  sorry

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ r, score chosen ≤ score r) : chosen ≠ truth := by
  sorry

end UMDCBiasChallenge
