module
public import Mathlib
public noncomputable section

namespace OverlapHybrid

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
abbrev Triple := ℕ × ℕ × ℕ

def tips (X : Finset ℕ) : Finset V := X.image Sum.inl
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd

def net (G : Graph) (X : Finset ℕ) : Prop :=
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  tips X ⊆ G.vertices ∧ (∀ x, Sum.inl x ∈ G.vertices → x ∈ X) ∧
  G.root ∈ G.vertices ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  ∀ v ∈ G.vertices,
    let d := ((pre G.arcs v).card, (post G.arcs v).card)
    if X.card = 1 then v = G.root ∧ v ∈ tips X ∧ d = (0,0) else
    if v = G.root then v ∉ tips X ∧ d = (0,2) else
    if v ∈ tips X then d = (1,0) else d = (1,2) ∨ d = (2,1)

def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card
def tree (G : Graph) (X : Finset ℕ) : Prop := X.Nonempty ∧ net G X ∧ rank G = 0

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v

def relTriples (A : Finset Arc) (Y : Finset ℕ) : Finset Triple := by
  classical
  exact (Y ×ˢ (Y ×ˢ Y)).filter fun ⟨x,y,z⟩ => x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∃ v, reaches A v (.inl x) ∧ reaches A v (.inl y) ∧ ¬ reaches A v (.inl z)

def switching (N : Graph) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (pre A v).card = 1

structure InputTree where
  leaves : Finset ℕ
  G : Graph

abbrev Profile := List InputTree
def unionLeaves (P : Profile) := (P.map InputTree.leaves).foldr (· ∪ ·) ∅
def leafSets (P : Profile) := (P.map InputTree.leaves).toFinset
def partialLabels (P : Profile) := (unionLeaves P).filter fun x => !(P.all fun t => x ∈ t.leaves)
def anchorMissing (P : Profile) := (P.map fun t => ((unionLeaves P) \ t.leaves).card).min?.getD 0
def good (P : Profile) : Prop := P ≠ [] ∧ ∀ T ∈ P, tree T.G T.leaves

def Displays (N : Graph) (T : InputTree) : Prop :=
  ∃ A, switching N A ∧ relTriples A T.leaves = relTriples T.G.arcs T.leaves

def Feasible (P : Profile) (k : ℕ) : Prop :=
  ∃ N, net N (unionLeaves P) ∧ rank N ≤ k ∧ ∀ T ∈ P, Displays N T

def groupCodes (P : Profile) (Y : Finset ℕ) : Finset (Finset Triple) :=
  ((P.filter fun t => t.leaves == Y).map fun t => relTriples t.G.arcs Y).toFinset

def uniqueCodes (P : Profile) :=
  (P.map fun t => (t.leaves,relTriples t.G.arcs t.leaves)).toFinset

def copyV (i : ℕ) : V → V
  | .inl x => .inl x
  | .inr x => .inr (Nat.pair i x)

def displayVertices (P : Profile) : Finset V :=
  (P.zipIdx.map fun ti => ti.1.G.vertices.image (copyV ti.2)).foldr (· ∪ ·) ∅

def displayArcs (P : Profile) : Finset Arc :=
  (P.zipIdx.map fun ti => ti.1.G.arcs.image fun e => (copyV ti.2 e.1,copyV ti.2 e.2)).foldr (· ∪ ·) ∅

structure Bags where
  count : ℕ
  bag : ℕ → Finset V
  parent : ℕ → ℕ

def WidthAtMost (verts : Finset V) (arcs : Finset Arc) (k : ℕ) : Prop :=
  ∃ B : Bags, 0 < B.count ∧ (∀ i < B.count, 0 < i → B.parent i < i) ∧
    (∀ i < B.count, B.bag i ⊆ verts ∧ (B.bag i).card ≤ k+1) ∧
    (∀ v ∈ verts, ∃ i < B.count, v ∈ B.bag i) ∧
    (∀ e ∈ arcs, ∃ i < B.count, e.1 ∈ B.bag i ∧ e.2 ∈ B.bag i) ∧
    ∀ i < B.count, ∀ j < i, B.bag i ∩ B.bag j ⊆ B.bag (B.parent i)

def Edited (P : Profile) (T : InputTree) (r : ℕ) (N : Graph) : Prop :=
  let a := ((unionLeaves P) \ T.leaves).card
  let p := 2*(a+r)
  net N (unionLeaves P) ∧ rank N = r ∧ T.G.vertices ⊆ N.vertices ∧
  (N.vertices \ (T.G.vertices ∪ tips (unionLeaves P))).card = a+2*r ∧
  (T.G.arcs \ N.arcs).card ≤ p ∧ (N.arcs \ T.G.arcs).card ≤ 2*p+r


/-- The monotone cluster test, allowing the empty observation and unary observations. -/
def Cluster (G : Graph) (Y C : Finset ℕ) : Prop :=
  C ⊆ Y ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ Y, z ∉ C → x ≠ y → (x,y,z) ∈ relTriples G.arcs Y

/-- A template numbers the root zero and gives every nonroot component two
distinct slot markers. Donor numbers may coincide. Taxa are left symbols,
slot markers are right symbols. -/
structure Template where
  rank : ℕ
  donor : ℕ → Bool → ℕ
  home : ℕ → ℕ
  choice : ℕ → ℕ → Bool

def slot (j : ℕ) (side : Bool) : V := .inr (2*j + if side then 1 else 0)

def selected (K : Template) (i u v : ℕ) : Prop :=
  0 < v ∧ v ≤ K.rank ∧ K.donor v (K.choice i v) = u

def block (K : Template) (T : InputTree) (i c : ℕ) : Finset ℕ := by
  classical
  exact T.leaves.filter fun x => Relation.ReflTransGen (selected K i) c (K.home x)

def reps (K : Template) (T : InputTree) (i c : ℕ) : V → Finset ℕ
  | .inl x => if K.home x = c ∧ x ∈ T.leaves then {x} else ∅
  | .inr a =>
    let j := a/2
    if 0 < j ∧ j ≤ K.rank ∧ K.donor j (K.choice i j) = c ∧ slot j (K.choice i j) = .inr a
    then block K T i j else ∅

def symbols (P : Profile) (K : Template) (c : ℕ) : Finset V :=
  tips ((unionLeaves P).filter fun x => K.home x = c) ∪
  (((Finset.range (K.rank+1)).filter (fun j => 0 < j)).biUnion fun j =>
    ((Finset.univ : Finset Bool).filter fun b => K.donor j b = c).image (slot j))

def LocalTriple (P : Profile) (K : Template) (c : ℕ) (x y z : V) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ i (hi : i < P.length),
    ∃ a ∈ reps K P[i] i c x, ∃ b ∈ reps K P[i] i c y,
    ∃ d ∈ reps K P[i] i c z, (a,b,d) ∈ relTriples P[i].G.arcs P[i].leaves

def CompatibleComponent (P : Profile) (K : Template) (c : ℕ) : Prop :=
  ∀ S : Finset V, S ⊆ symbols P K c → 2 ≤ S.card →
    ∃ A : Finset V, A ⊆ S ∧ A.Nonempty ∧ A ≠ S ∧
      ∀ a ∈ A, ∀ b ∈ S, b ∉ A → ∀ z ∈ S, ¬ LocalTriple P K c a b z

def TemplateOK (P : Profile) (K : Template) : Prop :=
  (∀ j, 0 < j → j ≤ K.rank → ∀ b, K.donor j b < j) ∧
  (∀ x ∈ unionLeaves P, K.home x ≤ K.rank) ∧
  (∀ c ≤ K.rank, (symbols P K c).Nonempty ∧ CompatibleComponent P K c) ∧
  ∀ i (hi : i < P.length), ∀ c ≤ K.rank, Cluster P[i].G P[i].leaves (block K P[i] i c)

/-- Binary, length-delimited, independent of numeric label magnitude. -/
def encNat (n : ℕ) : List Bool :=
  let ds := Nat.toDigits 2 n
  List.replicate ds.length true ++ [false] ++ ds.map (· == '1')
def encV : V → List Bool
  | .inl n => false :: encNat n
  | .inr n => true :: encNat n
def encList {α : Type} (f : α → List Bool) (xs : List α) : List Bool :=
  encNat xs.length ++ xs.flatMap f
def vKey : V → ℕ
  | .inl x => 2*x
  | .inr x => 2*x+1
def vList (U : Finset V) : List V := U.toList.mergeSort (fun v w => decide (vKey v ≤ vKey w))
def aList (A : Finset Arc) : List Arc := A.toList.mergeSort fun u v =>
  decide (Nat.pair (vKey u.1) (vKey u.2) ≤ Nat.pair (vKey v.1) (vKey v.2))
def encode (P : Profile) (k : ℕ) : List Bool :=
  encNat k ++ encList (fun T => encList encNat (T.leaves.toList.mergeSort (fun x y => decide (x ≤ y))) ++
    encV T.G.root ++ encList encV (vList T.G.vertices) ++
    encList (fun e => encV e.1 ++ encV e.2) (aList T.G.arcs)) P

inductive Action where
  | halt (answer : Bool)
  | step (next : ℕ) (symbol : Option Bool) (right : Bool)
structure Machine where
  states : ℕ
  run : ℕ → Option Bool → Action

def FiniteControl (M : Machine) : Prop :=
  0 < M.states ∧ ∀ q < M.states, ∀ s q' b d, M.run q s = .step q' b d → q' < M.states

def readOutput : List (Option Bool) → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readOutput rest

def simulate (M : Machine) : ℕ → ℕ → List (Option Bool) → Option Bool → List (Option Bool) → Option (Bool × List Bool)
  | 0, _, _, _, _ => none
  | fuel+1, q, L, x, R =>
    match M.run q x with
    | .halt ans => some (ans,readOutput (x::R))
    | .step q' b true => simulate M fuel q' (b::L) (R.head?.join) (R.drop 1)
    | .step q' b false => simulate M fuel q' (L.drop 1) (L.head?.join) (b::R)

def DecidesIn (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ Feasible P k)

def FPT (parameter : Profile → ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → DecidesIn M P k (f (parameter P k) * ((encode P k).length+1)^c)

def encodeNet (N : Graph) : List Bool :=
  encV N.root ++ encList encV (vList N.vertices) ++ encList (fun e => encV e.1 ++ encV e.2) (aList N.arcs)

def FindsIn (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ Feasible P k) ∧ (ans = true →
      ∃ N, net N (unionLeaves P) ∧ (∀ T ∈ P, Displays N T) ∧ rank N ≤ k ∧
        (∀ r, Feasible P r → rank N ≤ r) ∧ out = encodeNet N)

def FPTBuild (parameter : Profile → ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → FindsIn M P k (f (parameter P k) * ((encode P k).length+1)^c)

end OverlapHybrid

namespace OverlapHybridChallenge
open OverlapHybrid

theorem restriction_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) (Y : Finset ℕ) :
    (groupCodes P Y).card ≤ 2^k := by
  sorry

theorem total_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    (uniqueCodes P).card ≤ (leafSets P).card * 2^k := by
  sorry

theorem leafset_bound {P : Profile} (h : good P) :
    (leafSets P).card ≤ 2^(partialLabels P).card ∧ anchorMissing P ≤ (partialLabels P).card := by
  sorry

theorem width_bound {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    WidthAtMost (displayVertices P) (displayArcs P) (P.length*(k+2)-1) := by
  sorry

theorem edits_exact {P : Profile} {T : InputTree} {k : ℕ} (hp : good P)
    (hT : T ∈ P) (hn : 2 ≤ T.leaves.card) :
    Feasible P k ↔ ∃ r ≤ k, ∃ N, Edited P T r N ∧ ∀ t ∈ P, Displays N t := by
  sorry

theorem fpt_masks_anchor : FPT (fun P k => k + (leafSets P).card + anchorMissing P) := by
  sorry

theorem fpt_missing : FPT (fun P k => k + (partialLabels P).card) := by
  sorry

theorem template_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  sorry

theorem fpt_tree_count : FPTBuild (fun P k => k + P.length) := by
  sorry

theorem fpt_mask_count : FPTBuild (fun P k => k + (leafSets P).card) := by
  sorry

theorem constructive_decides {p : Profile → ℕ → ℕ} (h : FPTBuild p) : FPT p := by
  sorry

end OverlapHybridChallenge
