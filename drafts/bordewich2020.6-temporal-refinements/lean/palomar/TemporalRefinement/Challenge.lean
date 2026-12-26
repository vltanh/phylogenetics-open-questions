module
public import Mathlib
public noncomputable section

namespace TemporalRefinement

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

def net (binary : Bool) (G : Graph) (X : Finset ℕ) : Prop :=
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  tips X ⊆ G.vertices ∧ (∀ x, Sum.inl x ∈ G.vertices → x ∈ X) ∧
  G.root ∈ G.vertices ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  ∀ v ∈ G.vertices,
    let d := ((pre G.arcs v).card, (post G.arcs v).card)
    if X.card = 1 then v = G.root ∧ v ∈ tips X ∧ d = (0,0) else
    if v = G.root then v ∉ tips X ∧ d = (0,2) else
    if v ∈ tips X then d = (1,0) else d = (1,2) ∨ (d.2 = 1 ∧ 2 ≤ d.1 ∧ (binary = true → d.1 = 2))

def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card
def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v

def switching (N : Graph) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (pre A v).card = 1


abbrev Row := Finset (Finset ℕ)
structure Profile where
  taxa : Finset ℕ
  rows : Finset Row

def Laminar (A B : Finset ℕ) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def good (P : Profile) : Prop := P.taxa.Nonempty ∧ P.rows.Nonempty ∧
  ∀ t ∈ P.rows, (∀ C ∈ t, C ⊆ P.taxa ∧ 2 ≤ C.card ∧ C ≠ P.taxa) ∧
    ∀ C ∈ t, ∀ D ∈ t, Laminar C D

def maximalRows (P : Profile) := P.rows.filter fun t => ¬ ∃ u ∈ P.rows, t ⊂ u
def desc (A : Finset Arc) (X : Finset ℕ) (v : V) : Finset ℕ := by
  classical
  exact X.filter (fun x => reaches A v (.inl x))

def clades (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Row := by
  classical
  exact (N.vertices.image (desc A X)).filter (fun C => 2 ≤ C.card ∧ C ≠ X)

def Displays (N : Graph) (X : Finset ℕ) (t : Row) : Prop :=
  ∃ A, switching N A ∧ t ⊆ clades N A X

def treeChild (G : Graph) : Prop := ∀ v ∈ G.vertices, (post G.arcs v).Nonempty →
  ∃ w ∈ post G.arcs v, (pre G.arcs w).card = 1

def temporal (G : Graph) : Prop := ∃ time : V → ℕ, ∀ e ∈ G.arcs,
  if 2 ≤ (pre G.arcs e.2).card then time e.1 = time e.2 else time e.1 < time e.2

def valid (binary : Bool) (N : Graph) (X : Finset ℕ) : Prop :=
  net binary N X ∧ treeChild N ∧ temporal N

def Feasible (binary : Bool) (P : Profile) (k : ℕ) : Prop :=
  ∃ N, valid binary N P.taxa ∧ rank N ≤ k ∧ ∀ t ∈ P.rows, Displays N P.taxa t

def restrict (P : Profile) (x : ℕ) : Profile :=
  let X := P.taxa.erase x
  ⟨X, P.rows.image (fun t => (t.image (fun C => C.erase x)).filter (fun D => 2 ≤ D.card ∧ D ≠ X))⟩

def Shared (P : Profile) (x y : ℕ) : Prop :=
  x ∈ P.taxa ∧ y ∈ P.taxa ∧ x ≠ y ∧ ∀ t ∈ P.rows, ∀ C ∈ t, (x ∈ C ↔ y ∈ C)

def Reduced (P : Profile) : Prop := ∀ x y, ¬Shared P x y

def hierarchy (X : Finset ℕ) (t : Row) : Row := insert X (t ∪ X.image (fun x => {x}))

def children (X : Finset ℕ) (t : Row) (C : Finset ℕ) : Row :=
  (hierarchy X t).filter fun D => D ⊂ C ∧ ¬ ∃ E ∈ hierarchy X t, D ⊂ E ∧ E ⊂ C

def degree (X : Finset ℕ) (t : Row) (C : Finset ℕ) := (children X t C).card

def bottoms (X : Finset ℕ) (t : Row) : Row :=
  (hierarchy X t).filter fun C => 2 ≤ C.card ∧ ∀ D ∈ children X t C, D.card = 1

def polytomies (X : Finset ℕ) (t : Row) : Row := (hierarchy X t).filter (fun C => 3 ≤ degree X t C)

def depth (X : Finset ℕ) (t : Row) : ℕ :=
  X.sup fun x => ((polytomies X t).filter fun C => x ∈ C).card

def maxDepth (P : Profile) : ℕ := P.rows.sup (depth P.taxa)
def maxDegree (P : Profile) : ℕ := P.rows.sup fun t => (hierarchy P.taxa t).sup (degree P.taxa t)
def allBinary (P : Profile) := ∀ t ∈ P.rows, t.card = P.taxa.card-2

def resolutions (X : Finset ℕ) (t : Row) : Finset Row := by
  classical
  exact X.powerset.powerset.filter fun b => t ⊆ b ∧ b.card = X.card-2 ∧
    (∀ C ∈ b, 2 ≤ C.card ∧ C ≠ X) ∧ ∀ C ∈ b, ∀ D ∈ b, Laminar C D

def resolutionBound (P : Profile) : ℕ := (maximalRows P).sup fun t => (resolutions P.taxa t).card

def starProfile (m : ℕ) : Profile :=
  ⟨Finset.range (m+1), (Finset.range m).image (fun i => ({ {i,m} } : Row))⟩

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

def encNums (xs : Finset ℕ) : List Bool := encList encNat (xs.toList.mergeSort (· ≤ ·))
def orderBits (xs : List (List Bool)) := xs.mergeSort fun a b =>
  decide (Encodable.encode a ≤ Encodable.encode b)
def encode (P : Profile) (k : ℕ) : List Bool :=
  encNat k ++ encNums P.taxa ++ encList id (orderBits (P.rows.toList.map fun t =>
    encList id (orderBits (t.toList.map encNums))))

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

def encodeNet (N : Graph) : List Bool :=
  encV N.root ++ encList encV (vList N.vertices) ++ encList (fun e => encV e.1 ++ encV e.2) (aList N.arcs)

def FindsIn (binary : Bool) (M : Machine) (P : Profile) (k time : ℕ) : Prop :=
  let bits := (encode P k).map some
  ∃ ans out, simulate M time 0 [] bits.head?.join (bits.drop 1) = some (ans,out) ∧
    (ans = true ↔ Feasible binary P k) ∧ (ans = true →
      ∃ N, valid binary N P.taxa ∧ (∀ t ∈ P.rows, Displays N P.taxa t) ∧ rank N ≤ k ∧
        (∀ r, Feasible binary P r → rank N ≤ r) ∧ out = encodeNet N)

def FPTBuild (binary : Bool) (parameter : Profile → ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → FindsIn binary M P k (f (parameter P k) * ((encode P k).length+1)^c)


def FPTOn (binary : Bool) (eligible : Profile → ℕ → Prop) : Prop :=
  ∃ (M : Machine) (f : ℕ → ℕ) (c : ℕ), FiniteControl M ∧ Computable f ∧
  ∀ P k, good P → eligible P k → FindsIn binary M P k (f k * ((encode P k).length+1)^c)

end TemporalRefinement

namespace TemporalRefinementChallenge
open TemporalRefinement

theorem shared_safe {m : Bool} {P : Profile} {x y k : ℕ} (hp : good P) (h : Shared P x y) :
    Feasible m P k ↔ Feasible m (restrict P x) k := by
  sorry

theorem bottom_cap {m : Bool} {P : Profile} {t : Row} {k : ℕ}
    (hp : good P) (hn : 2 ≤ P.taxa.card) (hr : Reduced P) (ht : t ∈ P.rows) (hf : Feasible m P k) :
    (bottoms P.taxa t).card ≤ 2*k := by
  sorry

theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t := by
  sorry

theorem binary_oracle (m : Bool) : FPTOn m (fun P _ => allBinary P) := by
  sorry

theorem fpt_resolutions (m : Bool) : FPTBuild m (fun P k => k + resolutionBound P) := by
  sorry

theorem certificate {m : Bool} {P : Profile} {k R : ℕ} (hp : good P) (hr : resolutionBound P ≤ R)
    (h : ¬ Feasible m P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ (Finset.range (2^k+1)).sum (fun i => R^i) ∧
      ¬ Feasible m { P with rows := S } k := by
  sorry

theorem fpt_depth (m : Bool) : FPTBuild m (fun P k => k + maxDegree P + maxDepth P) := by
  sorry

theorem star_optimum {m : ℕ} (hm : 2 ≤ m) :
    Feasible false (starProfile m) (m-1) ∧ ∀ k, Feasible false (starProfile m) k → m-1 ≤ k := by
  sorry

theorem star_binary_obstruction {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ¬ Feasible true (starProfile m) k := by
  sorry

end TemporalRefinementChallenge
