module

public import Mathlib

public section

namespace MasnHardnessChallenge

/-- A finite rooted acyclic graph with labelled sinks. Unary vertices
are permitted in this representation until normalization. -/
structure Network (V α : Type) [DecidableEq V] where
  vertices : Finset V
  arcs : Finset (V × V)
  root : V
  label : V → Option α
  root_mem : root ∈ vertices
  arc_closed : ∀ e ∈ arcs, e.1 ∈ vertices ∧ e.2 ∈ vertices
  acyclic : ∀ v, ¬ Relation.TransGen (fun x y => (x, y) ∈ arcs) v v
  rooted : ∀ v ∈ vertices, Relation.ReflTransGen (fun x y => (x, y) ∈ arcs) root v
  root_indegree : (arcs.filter fun e => e.2 = root).card = 0
  bounded_indegree :
    ∀ v ∈ vertices, v ≠ root →
      1 ≤ (arcs.filter fun e => e.2 = v).card ∧ (arcs.filter fun e => e.2 = v).card ≤ 2
  bounded_outdegree : ∀ v ∈ vertices, (arcs.filter fun e => e.1 = v).card ≤ 2
  sink_iff : ∀ v, (∃ a, label v = some a) ↔ v ∈ vertices ∧
      (arcs.filter fun e => e.1 = v).card = 0
  distinct_labels : ∀ {u v a}, label u = some a → label v = some a → u = v

def IsReduced {V α : Type} [DecidableEq V] (N : Network V α) : Prop :=
  ∀ v ∈ N.vertices, (N.arcs.filter fun e => e.2 = v).card = 1 →
    (N.arcs.filter fun e => e.1 = v).card ≠ 1

def IsTree {V α : Type} [DecidableEq V] (N : Network V α) : Prop :=
  ∀ v ∈ N.vertices, v ≠ N.root → (N.arcs.filter fun e => e.2 = v).card = 1

def Labels {V α : Type} [DecidableEq V] [DecidableEq α]
    (N : Network V α) : Finset α :=
  N.vertices.biUnion (fun v => match N.label v with
    | none => ∅
    | some a => {a})

def Walk {V : Type} (E : V → V → Prop) (path : List V) : Prop :=
  ∀ e ∈ path.zip (path.drop 1), E e.1 e.2

/-- The embedding sends arcs to directed paths, whose intersections are
exactly the allowed common endpoints. The root image may be below the
network's root, since suppression discards a unary root. -/
def Displays {V α : Type} [DecidableEq V]
    (N : Network V α) (T : Network ℕ α) : Prop :=
  IsTree T ∧
    ∃ f : ℕ → V, ∃ path : ℕ × ℕ → List V,
      (∀ t ∈ T.vertices, f t ∈ N.vertices) ∧
      Set.InjOn f (↑T.vertices : Set ℕ) ∧
      (∀ t a, T.label t = some a → N.label (f t) = some a) ∧
      (∀ e ∈ T.arcs,
        (path e).head? = some (f e.1) ∧ (path e).getLast? = some (f e.2) ∧
          Walk (fun u v => (u, v) ∈ N.arcs) (path e) ∧
          (∀ t ∈ T.vertices, f t ∈ path e → t = e.1 ∨ t = e.2)) ∧
      (∀ e ∈ T.arcs, ∀ e' ∈ T.arcs, e ≠ e' →
        ∀ w ∈ path e, w ∈ path e' →
          ∃ t, (t = e.1 ∨ t = e.2) ∧ (t = e'.1 ∨ t = e'.2) ∧ w = f t)

noncomputable def AgreementOpt {V W α : Type}
    [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (N : Network V α) (P : Network W α) : ℕ := by
  classical
  exact ((Labels N ∩ Labels P).powerset.filter fun A =>
    ∃ T : Network ℕ α, Labels T = A ∧ Displays N T ∧ Displays P T).sup Finset.card

inductive GraftVertex (V W α : Type) where
  | outer (v : V)
  | inner (label : α) (w : W)
  deriving DecidableEq

def mount {V W α β : Type} [DecidableEq V] [DecidableEq W]
    (N : Network V α) (P : Network W β) (v : V) : GraftVertex V W α :=
  match N.label v with
  | none => .outer v
  | some a => .inner a P.root

/-- Leaf-wise grafting before suppression of unary vertices. Every leaf
of the outer graph is replaced by the corresponding inner root. -/
noncomputable def graft {V W α β : Type}
    [DecidableEq V] [DecidableEq W] [DecidableEq α] [DecidableEq β]
    (N : Network V α) (P : Network W β) : Network (GraftVertex V W α) (α × β) := by
  classical
  let innerVertices := (Labels N).product P.vertices
  let innerArcs := (Labels N).product P.arcs
  refine {
    vertices := (N.vertices.image (mount N P)) ∪
      innerVertices.image (fun s => GraftVertex.inner s.1 s.2)
    arcs := (N.arcs.image (fun e => (mount N P e.1, mount N P e.2))) ∪
      innerArcs.image (fun e => (GraftVertex.inner e.1 e.2.1, GraftVertex.inner e.1 e.2.2))
    root := mount N P N.root
    label := fun v => match v with
      | .outer _ => none
      | .inner a w => if a ∈ Labels N then (P.label w).map (fun b => (a, b)) else none
    root_mem := ?_
    arc_closed := ?_
    acyclic := ?_
    rooted := ?_
    root_indegree := ?_
    bounded_indegree := ?_
    bounded_outdegree := ?_
    sink_iff := ?_
    distinct_labels := ?_ }
  all_goals sorry

abbrev Triple (q : ℕ) := Fin q × Fin q × Fin q

def Matching {q : ℕ} (M : Finset (Triple q)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2.1 ≠ f.2.1 ∧ e.2.2 ≠ f.2.2

def DegreeThree {q : ℕ} (M : Finset (Triple q)) : Prop :=
  ∀ i : Fin q,
    (M.filter fun e => e.1 = i).card ≤ 3 ∧
    (M.filter fun e => e.2.1 = i).card ≤ 3 ∧
    (M.filter fun e => e.2.2 = i).card ≤ 3

noncomputable def MatchingOpt {q : ℕ} (M : Finset (Triple q)) : ℕ := by
  classical
  exact (M.powerset.filter Matching).sup Finset.card

def PairFamily {q : ℕ} (M : Finset (Triple q)) : Finset (ℕ × ℕ) :=
  ((Finset.range q).image fun i => (i, q + i)) ∪
    ((Finset.range q).image fun i => (q + i, i)) ∪
    (M.image fun e => (e.1.val, e.2.2.val)) ∪
    (M.image fun e => (q + e.2.2.val, q + e.1.val))

def Offset {q : ℕ} (M : Finset (Triple q)) : ℕ :=
  6 * (2 * q + 1) + 2 * q + (PairFamily M).card + M.card

abbrev Instance := Network ℕ ℕ × Network ℕ ℕ

def IsInstance (I : Instance) : Prop :=
  IsTree I.1 ∧ IsReduced I.1 ∧ IsReduced I.2 ∧ Labels I.1 = Labels I.2

/-- Theorem 2. The uniform reduction writes the spine, bubble-sort
routing, and funnels given in the paper. The input-size exponent is cubic. -/
theorem exact_offset_reduction :
    ∃ c : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let I := build q M
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^3 ∧
          AgreementOpt I.1 I.2 = Offset M + MatchingOpt M ∧ Offset M ≤ 31 * q := by
  sorry

/-- Lemma 3. Collapsing whole pendant blocks gives an outer agreement
witness; grafting separate copies proves equality. -/
theorem graft_opt {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
    [DecidableEq X] [DecidableEq Y] [DecidableEq α] [DecidableEq β]
    (N₁ : Network V α) (N₂ : Network W α) (P₁ : Network X β) (P₂ : Network Y β)
    (hN : Labels N₁ = Labels N₂) (hP : Labels P₁ = Labels P₂) :
    AgreementOpt (graft N₁ P₁) (graft N₂ P₂) =
      AgreementOpt N₁ N₂ * AgreementOpt P₁ P₂ := by
  sorry

/-- The uniform gap transformation used in Theorem 1.
The rational threshold separates the negative promise from the value
returned by a factor-C approximation on the positive promise. The
manuscript separately proves polynomial construction time and cites
Petrank's NP-hard gap. -/
theorem fixed_factor_gap (δ C : ℚ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 1 ≤ C) :
    ∃ c d : ℕ, ∃ build : (q : ℕ) → Finset (Triple q) → Instance × ℚ,
      ∀ (q : ℕ) (M : Finset (Triple q)), 0 < q → DegreeThree M →
        let (I, threshold) := build q M
        let value := AgreementOpt I.1 I.2
        IsInstance I ∧ I.1.vertices.card + I.2.vertices.card ≤ c * (q + 1)^d ∧
          (MatchingOpt M = q → threshold < (value : ℚ) / C) ∧
          ((MatchingOpt M : ℚ) ≤ (1 - δ) * (q : ℚ) → (value : ℚ) ≤ threshold) := by
  sorry

end MasnHardnessChallenge
