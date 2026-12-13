module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace GuideIteration

abbrev DNA := Fin 4
abbrev Word := List DNA
abbrev Taxon (k : ℕ) := Fin (k + 4)
abbrev Vertex (k : ℕ) := Fin (2 * k + 6)
abbrev Edge (k : ℕ) := Fin (2 * k + 5)
abbrev Column (k : ℕ) := Taxon k → Option DNA
abbrev PairColumn := Option DNA × Option DNA
abbrev EdgeAlignment (k : ℕ) := Edge k → List PairColumn
abbrev Alignment (k : ℕ) := List (Vertex k → Option DNA)

def leaf {k : ℕ} (i : Taxon k) : Vertex k := Fin.castLE (by omega) i

def graphOf {k : ℕ} (ends : Edge k → Vertex k × Vertex k) : SimpleGraph (Vertex k) where
  Adj u v := u ≠ v ∧ ∃ e, ends e = (u, v) ∨ ends e = (v, u)
  symm := by
    constructor
    intro u v ⟨h, e, he⟩
    exact ⟨Ne.symm h, e, he.symm⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

noncomputable def incidentCount {k : ℕ} (ends : Edge k → Vertex k × Vertex k)
    (u : Vertex k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => u = (ends e).1 ∨ u = (ends e).2)).card

structure Tree (k : ℕ) where
  ends : Edge k → Vertex k × Vertex k
  distinctEnds : ∀ e, (ends e).1 ≠ (ends e).2
  edgeUnique : ∀ e f, (ends e = ends f ∨ ends e = (ends f).swap) → e = f
  isTree : (graphOf ends).IsTree
  vertexDegrees : ∀ u, incidentCount ends u = if u.val < k + 4 then 1 else 3

def cherry {k : ℕ} (T : Tree k) : Prop :=
  ∃ v, (graphOf T.ends).Adj (leaf (0 : Taxon k)) v ∧
    (graphOf T.ends).Adj (leaf (2 : Taxon k)) v

def raw {k : ℕ} (i : Taxon k) : Word :=
  if i = 0 then [1,1,0,1,1]
  else if i = 2 then [1,1,0,1,1,0]
  else if i = 3 then [1,1,1,1,0]
  else [1,1,1,1,1]

def wrongAlignment (k : ℕ) : List (Column k) :=
  [fun _ => some 1, fun _ => some 1,
   fun i => some (if i = 0 ∨ i = 2 then 0 else 1),
   fun _ => some 1,
   fun i => some (if i = 3 then 0 else 1),
   fun i => if i = 2 then some 0 else none]

def nonemptyPair (p : PairColumn) : Bool := p.1.isSome || p.2.isSome

def validEdges {k : ℕ} (T : Tree k) (labels : Vertex k → Word) (a : EdgeAlignment k) : Prop :=
  ∀ e, (a e).all nonemptyPair = true ∧
    (a e).filterMap Prod.fst = labels (T.ends e).1 ∧
    (a e).filterMap Prod.snd = labels (T.ends e).2

def «matches» {k : ℕ} (T : Tree k) (labels : Vertex k → Word) (a : EdgeAlignment k) : Prop :=
  (∀ i, labels (leaf i) = raw i) ∧ validEdges T labels a

noncomputable def affine (g₀ gₑ m : ℝ) :
    Option Bool → List PairColumn → ℝ
  | _, [] => 0
  | _, (some a, some b) :: rest =>
    (if a = b then 0 else m) + affine g₀ gₑ m none rest
  | last, (some _, none) :: rest =>
    (if last = some true then 0 else g₀) + gₑ + affine g₀ gₑ m (some true) rest
  | last, (none, some _) :: rest =>
    (if last = some false then 0 else g₀) + gₑ + affine g₀ gₑ m (some false) rest
  | last, (none, none) :: rest => affine g₀ gₑ m last rest

noncomputable def cost {k : ℕ} (g₀ gₑ m : ℝ) (a : EdgeAlignment k) : ℝ :=
  ∑ e, affine g₀ gₑ m none (a e)

def projectEdges {k : ℕ} (T : Tree k) (a : Alignment k) : EdgeAlignment k :=
  fun e => (a.map fun c => (c (T.ends e).1, c (T.ends e).2)).filter nonemptyPair

def projectLeaves {k : ℕ} (a : Alignment k) : List (Column k) :=
  (a.map fun c i => c (leaf i)).filter
    (fun c => (List.finRange (k + 4)).any fun i => (c i).isSome)

noncomputable def transition (q : ℝ) (a b : DNA) : ℝ :=
  (if a = b then q else 0) + (1-q)/4

noncomputable def siteMass {k : ℕ} (T : Tree k) (q : Edge k → ℝ) (c : Column k) : ℝ :=
  ∑ state : Vertex k → DNA,
    if ∀ i, ∀ b, c i = some b → state (leaf i) = b then
      (1/4) * ∏ e, transition (q e) (state (T.ends e).1) (state (T.ends e).2)
    else 0

noncomputable def scaledLikelihood {k : ℕ} (T : Tree k) (q : Edge k → ℝ)
    (a : List (Column k)) : ℝ := 4 * 256^5 * (a.map (siteMass T q)).prod

def boundedFit {k : ℕ} (q : Edge k → ℝ) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1

def interiorFit {k : ℕ} (q : Edge k → ℝ) : Prop := ∀ e, 0 < q e ∧ q e < 1

noncomputable def terminalLossMass {k : ℕ} (T : Tree k) (q : Edge k → ℝ)
    (retain : Taxon k → ℝ) (c : Column k) : ℝ :=
  siteMass T q c * ∏ i, if (c i).isSome then retain i else 1 - retain i

def split {k : ℕ} (T : Tree k) (s : Finset (Taxon k)) : Prop :=
  2 ≤ s.card ∧ s.card + 2 ≤ k + 4 ∧
  ∃ b : Vertex k → Bool, (∀ i, b (leaf i) = true ↔ i ∈ s) ∧
    (Finset.univ.filter (fun e => b (T.ends e).1 ≠ b (T.ends e).2)).card = 1

/-- Choose the oriented representative containing the first taxon. -/
noncomputable def missing {k : ℕ} (truth candidate : Tree k) : ℕ := by
  classical
  exact (Finset.univ.filter fun s => (0 : Taxon k) ∈ s ∧ split truth s ∧ ¬ split candidate s).card

def iterationBound (k L : ℕ) : ℕ := (2*k+5) * (8+2*L)

end GuideIteration
