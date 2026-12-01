import Mathlib

/-!
Canonical definitions, including the literal finite directed multigraph model.
Multiplicity is at most two, as forced by the source degree conditions.
The root is not fixed to a vertex label. Isomorphisms forget all port orders.
-/

noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset

abbrev Raw (V : Type*) := V → V → Fin 3

section GraphDefinitions
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def indegree (G : Raw V) (v : V) : ℕ := ∑ u, (G u v).val
def outdegree (G : Raw V) (v : V) : ℕ := ∑ w, (G v w).val
def arcs (G : Raw V) : ℕ := ∑ v, outdegree G v
def Edge (G : Raw V) (u v : V) : Prop := 0 < (G u v).val

inductive Walk {A : Type*} (R : A → A → Prop) : A → A → Prop
  | refl (v : A) : Walk R v v
  | append {u v w : A} : Walk R u v → R v w → Walk R u w

def AwayEdge (G : Raw V) (c u v : V) : Prop :=
  u ≠ c ∧ v ≠ c ∧ (Edge G u v ∨ Edge G v u)

def Biconnected (G : Raw V) : Prop :=
  ∀ c u v, u ≠ c → v ≠ c → Walk (AwayEdge G c) u v

/-- A finite DAG is represented by an actual strict topological ranking. -/
def Ranked (G : Raw V) : Prop :=
  ∃ rank : V → ℕ, ∀ u v, Edge G u v → rank u < rank v

def RootPattern (G : Raw V) (r : V) : Prop :=
  indegree G r = 0 ∧ outdegree G r = 2 ∧
    ∀ v, v ≠ r →
      (indegree G v = 1 ∧ outdegree G v = 2) ∨
      (indegree G v = 2 ∧ outdegree G v ≤ 1) ∨
      (indegree G v = 1 ∧ outdegree G v = 0)

def SourceGood (k : ℕ) (G : Raw V) : Prop :=
  (∃ r, RootPattern G r) ∧ Ranked G ∧ Biconnected G ∧
    (univ.filter (fun v => indegree G v = 2)).card = k

def GraphIso (G : Raw V) (H : Raw W) : Prop :=
  ∃ e : V ≃ W, ∀ u v, G u v = H (e u) (e v)

def rawSetoid (k : ℕ) : Setoid {G : Raw V // SourceGood k G} where
  r G H := GraphIso G.1 H.1
  iseqv := {
    refl := fun G => ⟨Equiv.refl _, fun _ _ => rfl⟩
    symm := by
      rintro G H ⟨e, h⟩
      exact ⟨e.symm, fun u v => by simpa using (h (e.symm u) (e.symm v)).symm⟩
    trans := by
      rintro G H K ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, fun u v => (he u v).trans (hf (e u) (e v))⟩ }

abbrev SourceClass (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  Quotient (rawSetoid (V := V) k)

noncomputable def g (k : ℕ) : ℕ :=
  by
    classical
    exact ∑ n ∈ range (3 * k), Fintype.card (SourceClass (Fin n) k)

def relabelRaw (e : V ≃ W) (G : Raw V) : Raw W :=
  fun u v => G (e.symm u) (e.symm v)

end GraphDefinitions

inductive Kind where
  | root | split | sink | through
  deriving DecidableEq, Fintype

def Kind.input : Kind → ℕ
  | .root => 0
  | .split => 1
  | .sink | .through => 2

def Kind.output : Kind → ℕ
  | .root | .split => 2
  | .sink => 0
  | .through => 1

def Kind.retic : Kind → ℕ
  | .sink | .through => 1
  | _ => 0

abbrev OutPort {V : Type*} (t : V → Kind) := (v : V) × Fin (t v).output
abbrev InPort {V : Type*} (t : V → Kind) := (v : V) × Fin (t v).input
abbrev OrderedRaw (V : Type*) := V → Fin 2 → Option V

section OrderedDefinitions
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def forget (O : OrderedRaw V) : Raw V := fun u v =>
  ⟨(univ.filter (fun j : Fin 2 => O u j = some v)).card, by
    have h := card_filter_le (s := (univ : Finset (Fin 2)))
      (p := fun j => O u j = some v)
    simp only [card_univ, Fintype.card_fin] at h
    omega⟩

def Typed (t : V → Kind) (O : OrderedRaw V) : Prop :=
  (∀ v, indegree (forget O) v = (t v).input) ∧
  (∀ v j, O v j ≠ none ↔ j.val < (t v).output)

abbrev Ordered (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {P : (V → Kind) × OrderedRaw V // Typed P.1 P.2 ∧ SourceGood k (forget P.2)}

def OrderedIso (P : (V → Kind) × OrderedRaw V)
    (Q : (W → Kind) × OrderedRaw W) : Prop :=
  ∃ e : V ≃ W,
    (∀ v, P.1 v = Q.1 (e v)) ∧
    (∀ v j, (P.2 v j).map e = Q.2 (e v) j)

def orderedSetoid (k : ℕ) : Setoid (Ordered V k) where
  r P Q := OrderedIso P.1 Q.1
  iseqv := {
    refl := by
      intro P
      refine ⟨Equiv.refl _, fun _ => rfl, ?_⟩
      intro v j
      simp
    symm := by
      rintro P Q ⟨e, ht, ho⟩
      refine ⟨e.symm, fun v => by simpa using (ht (e.symm v)).symm, ?_⟩
      intro v j
      have h := congrArg (Option.map e.symm) (ho (e.symm v) j)
      simpa [Option.map_map, Function.comp_def] using h.symm
    trans := by
      rintro P Q R ⟨e, he, hoe⟩ ⟨f, hf, hof⟩
      refine ⟨e.trans f, fun v => (he v).trans (hf (e v)), ?_⟩
      intro v j
      have h := congrArg (Option.map f) (hoe v j)
      simpa [Option.map_map, Function.comp_def] using h.trans (hof (e v) j) }

abbrev OrderedClass (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  Quotient (orderedSetoid (V := V) k)

def relabelOrderedRaw (e : V ≃ W) (P : (V → Kind) × OrderedRaw V) :
    (W → Kind) × OrderedRaw W :=
  (fun v => P.1 (e.symm v), fun v j => (P.2 (e.symm v) j).map e)

def Assignments {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) :=
  {f : A → B // ∀ b, Fintype.card {a // f a = b} = capacity b}

noncomputable instance assignmentsFintype {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) : Fintype (Assignments (A := A) capacity) := by
  unfold Assignments
  exact Fintype.ofFinite _

end OrderedDefinitions

section CaterpillarDefinitions

/-- The parameter q gives k=q+2 reticulations and q+1 vertices on each stem. -/
inductive Node (q : ℕ) where
  | root : Node q
  | stem : Bool → Fin (q + 1) → Node q
  | sink : Fin (q + 2) → Node q
  deriving DecidableEq, Fintype

def attach {q : ℕ} (i : Fin (q + 2)) : Fin (q + 1) :=
  ⟨min i.val q, by omega⟩

def MatchEdge {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : Node q → Node q → Prop
  | .root, .stem _ j => j.val = 0
  | .stem a i, .stem b j => a = b ∧ j.val = i.val + 1
  | .stem false i, .sink j => i = attach j
  | .stem true i, .sink j => i = attach (π j)
  | _, _ => False

noncomputable def matching {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : Raw (Node q) := by
  classical
  exact fun u v => if MatchEdge π u v then 1 else 0

def endpointFlip (q : ℕ) (b : Bool) : Equiv.Perm (Fin (q + 2)) :=
  if b then Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩ else Equiv.refl _

def variants {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    Finset (Equiv.Perm (Fin (q + 2))) :=
  univ.image (fun choice : Bool × Bool × Bool =>
    (endpointFlip q choice.2.2).trans
      ((if choice.1 then π.symm else π).trans (endpointFlip q choice.2.1)))

end CaterpillarDefinitions
end GeneratorGrowth

-- BEGIN CHALLENGE TARGETS

namespace GeneratorGrowthChallenge
open GeneratorGrowth Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem source_dimensions {k : ℕ} {G : Raw V} (h : SourceGood k G) :
    arcs G + 1 = Fintype.card V + k ∧ Fintype.card V < 3 * k := by
  sorry

theorem source_ordering {k : ℕ} {G : Raw V} (hG : SourceGood k G) :
    ∃ P : Ordered V k, forget P.1.2 = G := by
  sorry

theorem ordered_rigidity {k : ℕ} {P : Ordered V k} (e : Equiv.Perm V)
    (ho : ∀ v j, (P.1.2 v j).map e = P.1.2 (e v) j) : e = Equiv.refl V := by
  sorry

theorem assignment_realization {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) (f : A → B)
    (h : ∀ b, Fintype.card {a // f a = b} = capacity b) :
    ∃ E : A ≃ ((b : B) × Fin (capacity b)), ∀ a, (E a).1 = f a := by
  sorry

theorem assignment_count {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) ≤ (Fintype.card A).factorial := by
  sorry

theorem source_count_by_vertices (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  sorry

theorem generator_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (256 * k) ^ k := by
  sorry

theorem matching_source_good {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    SourceGood (q + 2) (matching π) := by
  sorry

theorem matching_iso_variants {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (h : GraphIso (matching π) (matching σ)) : σ ∈ variants π := by
  sorry

theorem variants_card {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : (variants π).card ≤ 8 := by
  sorry

theorem generator_lower (k : ℕ) (hk : 2 ≤ k) : k.factorial ≤ 8 * g k := by
  sorry

theorem generator_sandwich (k : ℕ) (hk : 2 ≤ k) :
    k.factorial ≤ 8 * g k ∧ g k ≤ (256 * k) ^ k := by
  sorry

end GeneratorGrowthChallenge
