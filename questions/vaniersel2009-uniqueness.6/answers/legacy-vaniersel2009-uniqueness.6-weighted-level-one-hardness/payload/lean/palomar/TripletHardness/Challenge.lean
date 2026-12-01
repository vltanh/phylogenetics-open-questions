import Mathlib

/-! Standalone Palomar targets. Intentional placeholders occur only here.
Both definition blocks are copied verbatim; no project module is imported. -/

-- BEGIN SHARED DEFINITIONS
namespace TripletHardness

abbrev Port := Option (Bool × ℕ)

/-- Rooted triplet relation at one gall (including repeated cut branches). -/
def portTriplet (p q r : Port) : Prop :=
  (p = q ∧ p ≠ r) ∨
  (p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    match p, q, r with
    | some (s,i), some (t,j), some (u,k) => s = t ∧ (u ≠ s ∨ (k < i ∧ k < j))
    | some (s,_), some (t,_), none => s = t
    | none, some (t,j), some (u,k) => t ≠ u ∨ k < j
    | some (s,i), none, some (u,k) => s ≠ u ∨ k < i
    | _, _, _ => False)

/-- Compatibility when the three leaves have not necessarily separated yet. -/
def portCompatible (p q r : Port) : Prop :=
  (p = q ∧ p = r) ∨ portTriplet p q r

structure GallCode (ι : Type) where
  height : ℕ
  address : ι → Fin height → Port

/-- Equality of the parts of two addresses strictly before d. -/
def Before {ι : Type} (N : GallCode ι) (d : Fin N.height) (x y : ι) : Prop :=
  ∀ e : Fin N.height, e < d → N.address x e = N.address y e

/-- Display is determined at the first node where the three addresses separate. -/
def Displays {ι : Type} (N : GallCode ι) (x y z : ι) : Prop :=
  ∃ d : Fin N.height, Before N d x y ∧ Before N d x z ∧
    portTriplet (N.address x d) (N.address y d) (N.address z d)

inductive Taxon (α : Type)
  | a | b | c | z | var (v : α)
  deriving DecidableEq, Fintype

open Taxon

/-- Four displayed triplets defining the four-leaf gall. -/
def Scaffold {α : Type} (N : GallCode (Taxon α)) : Prop :=
  Displays N a b z ∧ Displays N a z c ∧ Displays N b z a ∧ Displays N c z b

/-- Two triplets force a variable into the open a--b interval. -/
def Good {α : Type} (N : GallCode (Taxon α)) (v : α) : Prop :=
  Displays N (var v) b a ∧ Displays N b z (var v)

noncomputable def bit (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

noncomputable def anchorCount {α : Type} (N : GallCode (Taxon α)) : ℚ :=
  bit (Displays N a b z) + bit (Displays N a z c) +
  bit (Displays N b z a) + bit (Displays N c z b)

noncomputable def guardCount {α : Type} (N : GallCode (Taxon α)) (v : α) : ℚ :=
  bit (Displays N (var v) b a) + bit (Displays N b z (var v))

abbrev Weights (n : ℕ) := Fin n → Fin n → ℚ

def Nonnegative {n : ℕ} (W : Weights n) : Prop := ∀ u v, 0 ≤ W u v

def Loopless {n : ℕ} (W : Weights n) : Prop := ∀ u, W u u = 0

noncomputable def total {n : ℕ} (W : Weights n) : ℚ := ∑ u, ∑ v, W u v

noncomputable def orderScore {n : ℕ} (W : Weights n) (r : Fin n → ℕ) : ℚ :=
  ∑ u, ∑ v, W u v * bit (r u < r v)

/-- This is the actual weighted triplet objective, written edge by edge.
Each source edge gives its two endpoint guards and its data triplet.
After aggregation, each guard of v has weight equal to v's weighted degree. -/
noncomputable def networkScore {n : ℕ} (W : Weights n)
    (N : GallCode (Taxon (Fin n))) : ℚ :=
  total W * anchorCount N +
  ∑ u, ∑ v, W u v * (guardCount N u + guardCount N v +
    bit (Displays N z (var v) (var u)))

abbrev OrderMask (n : ℕ) := Fin n → Fin n → Bool

noncomputable def rankMask {n : ℕ} (r : Fin n → ℕ) : OrderMask n :=
  fun u v => decide (r u < r v)

noncomputable def orderMasks (n : ℕ) : Finset (OrderMask n) := by
  classical
  exact Finset.univ.filter (fun P => ∃ r : Fin n → ℕ, P = rankMask r)

noncomputable def maskScore {n : ℕ} (W : Weights n) (P : OrderMask n) : ℚ :=
  ∑ u, ∑ v, W u v * bit (P u v = true)

lemma orderMasks_nonempty (n : ℕ) : (orderMasks n).Nonempty := by
  classical
  refine ⟨rankMask (fun _ : Fin n => 0), ?_⟩
  simp only [orderMasks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ => 0, rfl⟩

/-- Finite maximum over the comparison patterns realizable by natural ranks. -/
noncomputable def orderOpt {n : ℕ} (W : Weights n) : ℚ :=
  (orderMasks n).sup' (orderMasks_nonempty n) (maskScore W)

/-- A rank realization using one gall; tied ranks lie in the same cut subtree. -/
noncomputable def canonical {n : ℕ} (r : Fin n → ℕ) : GallCode (Taxon (Fin n)) where
  height := 2
  address x d :=
    if d.val = 0 then
      match x with
      | a => some (false, 0)
      | b => some (false, Finset.univ.sup r + 2)
      | c => some (true, 0)
      | z => none
      | var v => some (false, r v + 1)
    else
      match x with
      | var v => some (false, v.val + 1)
      | _ => some (false, 0)

end TripletHardness
-- END SHARED DEFINITIONS

-- BEGIN UNWEIGHTED DEFINITIONS
namespace TripletHardness.Unweighted

structure Arcs (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n

def NoLoops {n m : ℕ} (A : Arcs n m) : Prop := ∀ e, A.tail e ≠ A.head e

/-- Global anchors a,c; private b,z for each arc; source-variable leaves. -/
inductive Leaf (n m : ℕ)
  | a | c | var (v : Fin n) | b (e : Fin m) | z (e : Fin m)
  deriving DecidableEq, Fintype

def localLabel {n m : ℕ} (e : Fin m) : Taxon (Fin n) → Leaf n m
  | .a => .a
  | .b => .b e
  | .c => .c
  | .z => .z e
  | .var v => .var v

def localCode {n m : ℕ} (N : GallCode (Leaf n m)) (e : Fin m) : GallCode (Taxon (Fin n)) where
  height := N.height
  address x d := N.address (localLabel e x) d

def BlockGood {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) (e : Fin m) : Prop :=
  Scaffold (localCode N e) ∧ Good (localCode N e) (A.tail e) ∧
    Good (localCode N e) (A.head e)

noncomputable def blockScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) (e : Fin m) : ℚ :=
  anchorCount (localCode N e) + guardCount (localCode N e) (A.tail e) +
    guardCount (localCode N e) (A.head e) +
    bit (Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)))

noncomputable def targetScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) : ℚ := ∑ e, blockScore A N e

noncomputable def sourceScore {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) : ℚ :=
  ∑ e, bit (r (A.tail e) < r (A.head e))

noncomputable def sourceMaskScore {n m : ℕ} (A : Arcs n m) (P : OrderMask n) : ℚ :=
  ∑ e, bit (P (A.tail e) (A.head e) = true)

noncomputable def sourceOpt {n m : ℕ} (A : Arcs n m) : ℚ :=
  (orderMasks n).sup' (orderMasks_nonempty n) (sourceMaskScore A)

def rankAt {ι : Type} (N : GallCode ι) (d : Fin N.height) (v : ι) : ℕ :=
  match N.address v d with | none => 0 | some (_,i) => i

/-- The cherry is a two-element set, so its order is immaterial. -/
abbrev Triplet (n m : ℕ) := Finset (Leaf n m) × Leaf n m

def observation {n m : ℕ} (A : Arcs n m) (x : Fin m × Fin 9) : Triplet n m :=
  let e := x.1
  match x.2.val with
  | 0 => ({.a, .b e}, .z e)
  | 1 => ({.a, .z e}, .c)
  | 2 => ({.b e, .z e}, .a)
  | 3 => ({.c, .z e}, .b e)
  | 4 => ({.var (A.tail e), .b e}, .a)
  | 5 => ({.b e, .z e}, .var (A.tail e))
  | 6 => ({.var (A.head e), .b e}, .a)
  | 7 => ({.b e, .z e}, .var (A.head e))
  | _ => ({.z e, .var (A.head e)}, .var (A.tail e))

def inputTriplets {n m : ℕ} (A : Arcs n m) : Finset (Triplet n m) :=
  Finset.univ.image (observation A)

def ProperTriplet {n m : ℕ} (t : Triplet n m) : Prop :=
  t.1.card = 2 ∧ t.2 ∉ t.1

def TripletDisplayed {n m : ℕ} (N : GallCode (Leaf n m)) (t : Triplet n m) : Prop :=
  ∃ x y, t.1 = {x,y} ∧ Displays N x y t.2

/-- The ordinary unweighted score on an actual set of rooted triplets. -/
noncomputable def inputScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) : ℚ :=
  ∑ t ∈ inputTriplets A, bit (TripletDisplayed N t)

abbrev Contains {n m : ℕ} (t : Triplet n m) (x : Leaf n m) : Prop := x ∈ t.1 ∨ x = t.2

noncomputable def occurrences {n m : ℕ} (A : Arcs n m) (x : Leaf n m) : ℕ := by
  classical
  exact ∑ t ∈ inputTriplets A, if Contains t x then 1 else 0

def degree {n m : ℕ} (A : Arcs n m) (v : Fin n) : ℕ :=
  ∑ e, if A.tail e = v ∨ A.head e = v then 1 else 0

/-- One gall with ordered variables and private lower anchors; all z leaves
share the bottom subtree. Distinct second coordinates separate tied classes. -/
noncomputable def canonicalCode {n m : ℕ} (r : Fin n → ℕ) : GallCode (Leaf n m) where
  height := 2
  address x d :=
    if d.val = 0 then
      match x with
      | .a => some (false,0)
      | .c => some (true,0)
      | .var v => some (false,r v + 1)
      | .b e => some (false,Finset.univ.sup r + 2 + e.val)
      | .z _ => none
    else
      match x with
      | .var v => some (false,v.val + 1)
      | .z e => some (false,e.val + 1)
      | _ => some (false,0)

end TripletHardness.Unweighted
-- END UNWEIGHTED DEFINITIONS


namespace TripletHardnessChallenge
open TripletHardness TripletHardness.Taxon TripletHardness.Unweighted

/-- Lemma 2.2: local scaffold completion. -/
theorem four_scaffold_completion {A B C Z : Port}
    (h2 : portCompatible A B Z) (h4 : portCompatible A Z C)
    (h3 : portCompatible B Z A) (h7 : portCompatible C Z B) :
    portCompatible A B C ∧ portCompatible C Z A ∧ portCompatible B Z C := by
  sorry

/-- Lemma 2.3: two-guard interval. -/
theorem two_guard_interval (s : Bool) (i j : ℕ) (hij : i < j) (V : Port) :
    (portTriplet V (some (s,j)) (some (s,i)) ∧
      portTriplet (some (s,j)) none V) ↔
    ∃ k : ℕ, V = some (s,k) ∧ i < k ∧ k < j := by
  sorry

/-- Lemma 2.2: supporting gall. -/
theorem scaffold_gall {α : Type} (N : GallCode (Taxon α)) (h : Scaffold N) :
    ∃ d : Fin N.height, ∃ s t : Bool, ∃ i j k : ℕ,
      Before N d a b ∧ Before N d a c ∧ Before N d a z ∧ s ≠ t ∧ i < j ∧
      N.address a d = some (s,i) ∧ N.address b d = some (s,j) ∧
      N.address c d = some (t,k) ∧ N.address z d = none := by
  sorry

/-- Lemma 3.2: unique first separator of a fixed pair. -/
theorem first_split_unique {ι : Type} (N : GallCode ι) {x y : ι}
    {d e : Fin N.height} (hd : Before N d x y)
    (hd' : N.address x d ≠ N.address y d) (he : Before N e x y)
    (he' : N.address x e ≠ N.address y e) : d = e := by
  sorry

/-- Lemma 3.1: distinct unordered-cherry observations. -/
theorem observation_injective {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    Function.Injective (observation A) := by
  sorry

/-- Lemma 3.1: exactly 9m proper distinct triplets. -/
theorem input_size_and_proper {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    (inputTriplets A).card = 9 * m ∧ ∀ t ∈ inputTriplets A, ProperTriplet t := by
  sorry

/-- Lemma 3.1: actual-set objective equals block sum. -/
theorem inputScore_eq {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) : inputScore A N = targetScore A N := by
  sorry

/-- Lemma 3.2: all good blocks synchronize. -/
theorem common_rank {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, ∀ e, BlockGood A N e →
      Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)) →
      r (A.tail e) < r (A.head e) := by
  sorry

/-- Lemma 3.3: injective loss-preserving repair. -/
theorem input_repair {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      inputScore A N ≤ 8 * (m : ℚ) + sourceScore A r := by
  sorry

/-- Lemma 3.4: exact canonical score. -/
theorem canonical_score {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r : Fin n → ℕ) : inputScore A (canonicalCode r) =
      8 * (m : ℚ) + sourceScore A r := by
  sorry

/-- Lemma 3.4: distinct canonical leaf addresses. -/
theorem canonical_injective {n m : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonicalCode (m := m) r).address := by
  sorry

/-- Theorem 1.1: strict-order optimum attainment. -/
theorem sourceOpt_attained_injective {n m : ℕ} (A : Arcs n m) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceScore A r = sourceOpt A := by
  sorry

/-- Theorem 1.1: exact unweighted set optimum. -/
theorem exact_optimum {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Leaf n m), inputScore A N = q}
      (8 * (m : ℚ) + sourceOpt A) := by
  sorry

/-- Theorem 4.1: L-reduction constants (17,1). -/
theorem reduction_bounds {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    8 * (m : ℚ) + sourceOpt A ≤ 17 * sourceOpt A ∧
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceOpt A - sourceScore A r ≤
      (8 * (m : ℚ) + sourceOpt A) - inputScore A N := by
  sorry

/-- Theorem 4.1: relative approximation transfer. -/
theorem approximation_transfer {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - 17 * ε) * sourceOpt A ≤ sourceScore A r := by
  sorry

/-- Theorem 4.2: exact actual-set occurrence counts. -/
theorem occurrence_formulas {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    occurrences A .a = 5 * m ∧ occurrences A .c = 2 * m ∧
    (∀ v, occurrences A (.var v) = 3 * degree A v) ∧
    (∀ e, occurrences A (.b e) = 7 ∧ occurrences A (.z e) = 7) := by
  sorry

/-- Theorem 4.2: at most nine outside two anchors. -/
theorem bounded_occurrences {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (hdeg : ∀ v, degree A v ≤ 3) (x : Leaf n m) (ha : x ≠ .a) (hc : x ≠ .c) :
    occurrences A x ≤ 9 := by
  sorry

/-- Theorem 4.3: constructive 17/18 family guarantee. -/
theorem reduction_family_approximation {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤
      inputScore A (canonicalCode r) := by
  sorry

end TripletHardnessChallenge
