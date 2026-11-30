import Mathlib

namespace SpeciesSplit

open scoped BigOperators

-- BEGIN CANONICAL DEFINITIONS

def cut (a b : Bool) : ℚ := if a = b then 0 else 1

def mono (a b c : Bool) : ℚ := if a = b ∧ b = c then 1 else 0

structure Triple (α : Type*) where
  a : α
  b : α
  c : α

inductive GeneTree (α : Type*) where
  | leaf (label : α)
  | fork (left right : GeneTree α)

inductive Image where
  | zero
  | one
  | mixed
  deriving DecidableEq

def joinImage : Image → Image → Image
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .mixed

def rootImage {α : Type*} (color : α → Bool) : GeneTree α → Image
  | .leaf a => if color a then .one else .zero
  | .fork l r => joinImage (rootImage color l) (rootImage color r)

/-- LCA duplications ancestral to the two-species split; terminal events omitted. -/
def duplication {α : Type*} (color : α → Bool) : GeneTree α → ℚ
  | .leaf _ => 0
  | .fork l r =>
      duplication color l + duplication color r +
      if joinImage (rootImage color l) (rootImage color r) = .mixed ∧
        (rootImage color l = .mixed ∨ rootImage color r = .mixed) then 1 else 0

def tripleTree {α : Type*} (t : Triple α) : GeneTree α :=
  .fork (.fork (.leaf t.a) (.leaf t.b)) (.leaf t.c)

/-- Probability of equal topologies in the literal nine-outcome neutral experiment. -/
def neutralMatch : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if i = j then (1 / 9 : ℚ) else 0

/-- Number of unordered pairs among the r distinct loci of a topology row. -/
def pairCount (r : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r)).powersetCard 2).card

def dataSize {ι : Type*} (I : Finset ι) (r : ι → ℕ) : ℚ :=
  ∑ i ∈ I, (r i : ℚ)

def profileDup {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (color : α → Bool) : ℚ :=
  ∑ i ∈ I, (r i : ℚ) * duplication color (tripleTree (T i))

/-- Only pairs of identical rooted triplets can share a rooted triple. -/
def profileStructure {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (penalty : ℚ) (color : α → Bool) : ℚ :=
  penalty / dataSize I r *
    ∑ i ∈ I, (pairCount (r i) : ℚ) * mono (color (T i).a) (color (T i).b) (color (T i).c)

def profileScore {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) : ℚ :=
  (1 - w) * profileDup I r T color + w * profileStructure I r T penalty color

def profileConstant {ι : Type*} (I : Finset ι) (r : ι → ℕ)
    (w penalty : ℚ) : ℚ :=
  w * penalty / dataSize I r * ∑ i ∈ I, (pairCount (r i) : ℚ)

/-- A signed multigraph: each row supplies its cherry edge and three pair corrections. -/
def signedRows {ι α : Type*} (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) : ℚ :=
  ∑ i ∈ I,
    (1 - w) * (r i : ℚ) * cut (color (T i).a) (color (T i).b) -
    w * penalty / (2 * dataSize I r) * (pairCount (r i) : ℚ) *
      (cut (color (T i).a) (color (T i).b) +
       cut (color (T i).a) (color (T i).c) +
       cut (color (T i).b) (color (T i).c))

def cloneTriple {α : Type*} (u v : α) : Triple (α ⊕ α) :=
  ⟨Sum.inl u, Sum.inr u, Sum.inl v⟩

def cutMass {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (color : α → Bool) : ℚ := ∑ e ∈ I, cut (color (u e)) (color (v e))

def mismatchMass {ι α : Type*} (I : Finset ι) (u : ι → α)
    (color clone : α → Bool) : ℚ := ∑ e ∈ I, cut (color (u e)) (clone (u e))

def cloneScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) : ℚ :=
  profileScore I (fun _ => 2) (fun e => cloneTriple (u e) (v e)) w 2
    (Sum.elim color clone)

def Proper {α : Type*} (color : α → Bool) : Prop :=
  ∃ a b, color a ≠ color b

def graphScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (color : α → Bool) : ℚ :=
  ∑ e ∈ I, weight e * cut (color (u e)) (color (v e))

def NegativeCover {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) : Prop :=
  ∀ e ∈ I, weight e < 0 → u e ∈ S ∨ v e ∈ S

def Agrees {α : Type*} (S : Set α) (color pins : α → Bool) : Prop :=
  ∀ a ∈ S, color a = pins a

/-- Edge-by-edge conditional score; the one-pinned cases are unary terms. -/
noncomputable def residualEdge {α : Type*} (S : Set α) (pins color : α → Bool)
    (a b : α) (w : ℚ) : ℚ := by
  classical
  exact if a ∈ S then
    if b ∈ S then w * cut (pins a) (pins b) else w * cut (pins a) (color b)
  else
    if b ∈ S then w * cut (color a) (pins b) else w * cut (color a) (color b)

noncomputable def residualScore {ι α : Type*} (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins color : α → Bool) : ℚ :=
  ∑ e ∈ I, residualEdge S pins color (u e) (v e) (weight e)

-- END CANONICAL DEFINITIONS

end SpeciesSplit

namespace SpeciesSplitChallenge

open SpeciesSplit
open scoped BigOperators
variable {ι α : Type*}

theorem cut_nonneg (a b : Bool) : 0 ≤ cut a b := by
  sorry

theorem cut_le_one (a b : Bool) : cut a b ≤ 1 := by
  sorry

theorem mono_cut_identity (a b c : Bool) :
    2 * mono a b c + cut a b + cut a c + cut b c = 2 := by
  sorry

theorem mono_clone_identity (a b c : Bool) :
    mono a b c = (1 - cut a b) * (1 - cut a c) := by
  sorry

theorem duplication_triplet (t : Triple α) (color : α → Bool) :
    duplication color (tripleTree t) = cut (color t.a) (color t.b) := by
  sorry

theorem neutral_match_value : neutralMatch = 1 / 3 := by
  sorry

theorem neutral_penalty_value : 1 / neutralMatch - 1 = 2 := by
  sorry

theorem pair_count_value (r : ℕ) : pairCount r = r.choose 2 := by
  sorry

theorem profile_signed_cut (I : Finset ι) (r : ι → ℕ)
    (T : ι → Triple α) (w penalty : ℚ) (color : α → Bool) :
    profileScore I r T w penalty color =
      profileConstant I r w penalty + signedRows I r T w penalty color := by
  sorry

theorem clone_score_formula (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) :
    cloneScore I u v w color clone =
      2 * (1 - w) * mismatchMass I u color clone +
      w / (I.card : ℚ) *
        ∑ e ∈ I, mono (color (u e)) (clone (u e)) (color (v e)) := by
  sorry

theorem aligned_score (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color : α → Bool) :
    cloneScore I u v w color color =
      w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) := by
  sorry

theorem clone_edge_bound (a b c : Bool) (w m : ℚ) (hw : 0 ≤ w) (hm : 0 < m) :
    w / m * (1 - cut a c) + (2 * (1 - w) - w / m) * cut a b ≤
      2 * (1 - w) * cut a b + w / m * mono a b c := by
  sorry

theorem clone_score_lower (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ)) :
    w / (I.card : ℚ) * ((I.card : ℚ) - cutMass I u v color) +
      (2 * (1 - w) - w / (I.card : ℚ)) * mismatchMass I u color clone ≤
    cloneScore I u v w color clone := by
  sorry

theorem clone_alignment_strict (I : Finset ι) (u v : ι → α)
    (w : ℚ) (color clone : α → Bool) (hw : 0 ≤ w) (hm : 0 < (I.card : ℚ))
    (hgap : 0 < 2 * (1 - w) - w / (I.card : ℚ))
    (hmis : 0 < mismatchMass I u color clone) :
    cloneScore I u v w color color < cloneScore I u v w color clone := by
  sorry

theorem default_alignment (I : Finset ι) (u v : ι → α)
    (color clone : α → Bool) (hm : 1 ≤ (I.card : ℚ)) :
    cloneScore I u v (1 / 2) color color ≤ cloneScore I u v (1 / 2) color clone := by
  sorry

theorem proper_of_positive_cut (I : Finset ι) (u v : ι → α)
    (color : α → Bool) (h : 0 < cutMass I u v color) : Proper color := by
  sorry

theorem proper_sum_lift (color : α → Bool) (h : Proper color) :
    Proper (Sum.elim color color : α ⊕ α → Bool) := by
  sorry

theorem default_reduction (I : Finset ι) (u v : ι → α) (K : ℚ)
    (hm : 1 ≤ (I.card : ℚ)) (hK : 0 < K) :
    (∃ color : α → Bool, K ≤ cutMass I u v color) ↔
      ∃ color clone : α → Bool, Proper (Sum.elim color clone : α ⊕ α → Bool) ∧
        cloneScore I u v (1 / 2) color clone ≤
          ((I.card : ℚ) - K) / (2 * (I.card : ℚ)) := by
  sorry

theorem cut_capacity_nonnegative (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (hS : NegativeCover I u v weight S)
    (e : ι) (he : e ∈ I) (hu : u e ∉ S) (hv : v e ∉ S) : 0 ≤ weight e := by
  sorry

theorem residual_score_identity (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins color : α → Bool) (h : Agrees S color pins) :
    graphScore I u v weight color = residualScore I u v weight S pins color := by
  sorry

theorem unary_shift (a b : ℚ) (color : Bool) :
    (if color then b else a) =
      min a b + (if color then b - min a b else a - min a b) ∧
      0 ≤ a - min a b ∧ 0 ≤ b - min a b := by
  sorry

theorem conditional_minimum_lifts (I : Finset ι) (u v : ι → α)
    (weight : ι → ℚ) (S : Set α) (pins best : α → Bool)
    (hb : Agrees S best pins)
    (hmin : ∀ color, Agrees S color pins →
      residualScore I u v weight S pins best ≤ residualScore I u v weight S pins color) :
    ∀ color, Agrees S color pins →
      graphScore I u v weight best ≤ graphScore I u v weight color := by
  sorry

end SpeciesSplitChallenge
