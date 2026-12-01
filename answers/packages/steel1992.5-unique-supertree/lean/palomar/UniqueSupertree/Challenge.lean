module
public import Mathlib
public noncomputable section

namespace UniqueSupertree

abbrev Labels := Finset ℕ
abbrev Hierarchy := Finset Labels

/-- All clades of a rooted leaf-labelled tree, including the root and leaves. -/
def Tree (U : Labels) (H : Hierarchy) : Prop :=
  U.Nonempty ∧ U ∈ H ∧ (∀ x ∈ U, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ U) ∧
  ∀ A ∈ H, ∀ B ∈ H, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Binary (U : Labels) (H : Hierarchy) : Prop :=
  Tree U H ∧ ∀ C ∈ H, 2 ≤ C.card →
    ∃ A ∈ H, ∃ B ∈ H, Disjoint A B ∧ A ∪ B = C

structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def Quartet.taxa (q : Quartet) : Labels := {q.a,q.b,q.c,q.d}

/-- Canonical order of the two pairs and of the entries in each pair. -/
def Quartet.valid (q : Quartet) (X : Labels) : Prop :=
  q.taxa ⊆ X ∧ q.taxa.card = 4 ∧ q.a < q.b ∧ q.c < q.d ∧ q.a < q.c

def Quartet.side (q : Quartet) (s : Bool) : Labels :=
  if s then {q.a, q.b} else {q.c, q.d}

def separates (C : Labels) (q : Quartet) : Prop :=
  (q.a ∈ C ∧ q.b ∈ C ∧ q.c ∉ C ∧ q.d ∉ C) ∨
  (q.c ∈ C ∧ q.d ∈ C ∧ q.a ∉ C ∧ q.b ∉ C)

def displays (H : Hierarchy) (q : Quartet) : Prop := ∃ C ∈ H, separates C q

/-- An unrooted source described by clades after removing one of its leaves. -/
structure Observation where
  taxa : Labels
  outgroup : ℕ
  clades : Hierarchy
deriving DecidableEq

def Observation.valid (s : Observation) (X : Labels) : Prop :=
  s.taxa ⊆ X ∧ s.outgroup ∈ s.taxa ∧ 3 ≤ s.taxa.card ∧ Tree (s.taxa.erase s.outgroup) s.clades

def quartetProfile (P : Finset Observation) (X : Labels) : Finset Quartet := by
  classical
  let pairs := X ×ˢ X
  let all := (pairs ×ˢ pairs).image fun p => Quartet.mk p.1.1 p.1.2 p.2.1 p.2.2
  exact all.filter fun q => ∃ s ∈ P, q.valid s.taxa ∧ displays s.clades q

/-- Every oriented source edge split extends to an edge split of the parent.
    Both orientations are allowed because the sources can have different outgroups. -/
def resolves (X : Labels) (H : Hierarchy) (s : Observation) : Prop :=
  s.taxa ⊆ X ∧ ∀ A ∈ s.clades, 2 ≤ A.card → 2 ≤ (s.taxa \ A).card →
    ∃ B ∈ H, A = B ∩ s.taxa ∨ A = s.taxa \ B

def distinguished (X : Labels) (H : Hierarchy) (Q : Finset Quartet) : Prop :=
  ∀ C ∈ H, 2 ≤ C.card → 2 ≤ (X \ C).card →
    ∃ q ∈ Q, separates C q ∧ ∀ D ∈ H, separates D q → D = C

abbrev Vertex (Q : Finset Quartet) := {q // q ∈ Q} × Bool

def intersectionGraph (Q : Finset Quartet) : SimpleGraph (Vertex Q) where
  Adj v w := v ≠ w ∧ ¬ Disjoint (v.1.1.side v.2) (w.1.1.side w.2)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Perfect elimination ordering characterization of chordal graphs. -/
def restricted (Q : Finset Quartet) (G : SimpleGraph (Vertex Q)) : Prop :=
  intersectionGraph Q ≤ G ∧ (∀ v w, G.Adj v w → v.1 ≠ w.1) ∧
  ∃ pos : Vertex Q → ℕ, Function.Injective pos ∧
    ∀ v x y, x ≠ y → pos v < pos x → pos v < pos y → G.Adj v x → G.Adj v y → G.Adj x y

def minimalRestricted (Q : Finset Quartet) (G : SimpleGraph (Vertex Q)) : Prop :=
  restricted Q G ∧ ∀ F, restricted Q F → F ≤ G → G ≤ F

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq

def hasTriple (H : Hierarchy) (t : Triple) : Prop :=
  ∃ C ∈ H, t.a ∈ C ∧ t.b ∈ C ∧ t.c ∉ C

def sourceTriples (U : Labels) (H : Hierarchy) : Finset Triple := by
  classical
  exact (((U ×ˢ U) ×ˢ U).image (fun p => Triple.mk p.1.1 p.1.2 p.2)).filter
    fun t => t.a < t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c ∧ hasTriple H t

def options (q : Quartet) (r : ℕ) (s : Bool) : Finset Triple :=
  if q.a = r then {⟨q.c,q.d,q.b⟩}
  else if q.b = r then {⟨q.c,q.d,q.a⟩}
  else if q.c = r then {⟨q.a,q.b,q.d⟩}
  else if q.d = r then {⟨q.a,q.b,q.c⟩}
  else if s then {⟨q.a,q.b,q.c⟩, ⟨q.a,q.b,q.d⟩}
  else {⟨q.c,q.d,q.a⟩, ⟨q.c,q.d,q.b⟩}

def exceptional (r : ℕ) (Q : Finset Quartet) := Q.filter fun q => r ∉ q.taxa

/-- Aho graph on restricted triples. Endpoints are connected irrespective of their order. -/
def ahoGraph (S : Labels) (R : Finset Triple) : SimpleGraph {x // x ∈ S} where
  Adj x y := x ≠ y ∧ ∃ t ∈ R, t.c ∈ S ∧
    ((t.a = x.val ∧ t.b = y.val) ∨ (t.a = y.val ∧ t.b = x.val))
  symm := ⟨by
    intro _ _ h
    obtain ⟨hne, t, ht, hc, hxy⟩ := h
    exact ⟨hne.symm, t, ht, hc, hxy.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def components (S : Labels) (R : Finset Triple) : Finset Labels := by
  classical
  exact S.attach.image fun x => (S.attach.filter (fun y => (ahoGraph S R).Reachable x y)).image Subtype.val

/-- Each recursive component is strictly smaller when there are at least two. -/
def build (S : Labels) (R : Finset Triple) : ℕ → Prop
  | 0 => S.card ≤ 1
  | fuel + 1 => S.card ≤ 1 ∨ (2 ≤ (components S R).card ∧ ∀ C ∈ components S R, build C R fuel)

/-- Equivalent cut criterion, useful as a specification for BUILD. -/
def buildable (U : Labels) (R : Finset Triple) : Prop :=
  ∀ S ⊆ U, 2 ≤ S.card → ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧
    ∀ t ∈ R, t.a ∈ S → t.b ∈ S → t.c ∈ S → (t.a ∈ A ↔ t.b ∈ A)

def branch (Q : Finset Quartet) (r : ℕ) (choice : {q // q ∈ exceptional r Q} → Bool)
    (q : Quartet) : Bool := if h : q ∈ exceptional r Q then choice ⟨q,h⟩ else false

def feasible (U : Labels) (r : ℕ) (Q : Finset Quartet) (extra : Finset Triple) : Prop :=
  ∃ choice, build U (extra ∪ Q.biUnion (fun q => options q r (branch Q r choice q))) U.card

/-- Subdivide the incoming edge of C, allowing a new root above the old root. -/
def attach (H : Hierarchy) (C : Labels) (x : ℕ) : Hierarchy := by
  classical
  exact insert {x} (insert (insert x C) (H.image (fun D => if C ⊂ D then insert x D else D)))

def enumerate (U : Labels) (r : ℕ) (Q : Finset Quartet) (S : Labels)
    (H : Hierarchy) (rest : List ℕ) : List Hierarchy := by
  classical
  exact match rest with
    | [] => if feasible U r Q (sourceTriples S H) then [H] else []
    | x :: xs => if feasible U r Q (sourceTriples S H) then
        H.toList.flatMap (fun C => enumerate U r Q (insert x S) (attach H C x) xs)
      else []

/-- A none event is one feasibility call. A some event is one emitted parent. -/
def trace (U : Labels) (r : ℕ) (Q : Finset Quartet) (S : Labels)
    (H : Hierarchy) (rest : List ℕ) : List (Option Hierarchy) := by
  classical
  exact none :: (match rest with
    | [] => if feasible U r Q (sourceTriples S H) then [some H] else []
    | x :: xs => if feasible U r Q (sourceTriples S H) then
        H.toList.flatMap (fun C => trace U r Q (insert x S) (attach H C x) xs)
      else [])

end UniqueSupertree

namespace UniqueSupertreeChallenge
open UniqueSupertree Filter Topology
open scoped BigOperators

theorem profile_characterization (X : Labels) (r : ℕ) (P : Finset Observation)
    (hr : r ∈ X) (hn : 4 ≤ X.card) (hp : ∀ s ∈ P, s.valid X) :
    (∃! H, Tree (X.erase r) H ∧ ∀ s ∈ P, resolves X H s) ↔
      (∃ H, Binary (X.erase r) H ∧ (∀ q ∈ quartetProfile P X, displays H q) ∧
        distinguished X H (quartetProfile P X)) ∧
        (∃! G, minimalRestricted (quartetProfile P X) G) := by
  sorry

theorem rooted_alternatives (X : Labels) (r : ℕ) (H : Hierarchy) (q : Quartet)
    (hr : r ∈ X) (ht : Tree (X.erase r) H) (hq : q.valid X) :
    displays H q ↔ ∃ b, ∀ t ∈ options q r b, hasTriple H t := by
  sorry

theorem branch_count (r : ℕ) (Q : Finset Quartet) :
    Fintype.card ({q // q ∈ exceptional r Q} → Bool) = 2 ^ (exceptional r Q).card := by
  sorry

theorem build_cut_criterion (U : Labels) (R : Finset Triple)
    (ht : ∀ t ∈ R, t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) :
    build U R U.card ↔ buildable U R := by
  sorry

theorem feasibility (X : Labels) (r : ℕ) (Q : Finset Quartet) (R : Finset Triple)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hR : ∀ t ∈ R, t.a ∈ X.erase r ∧ t.b ∈ X.erase r ∧ t.c ∈ X.erase r ∧
      t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) :
    feasible (X.erase r) r Q R ↔ ∃ H, Binary (X.erase r) H ∧
      (∀ q ∈ Q, displays H q) ∧ ∀ t ∈ R, hasTriple H t := by
  sorry

theorem insertion_count (U : Labels) (H : Hierarchy) (h : Binary U H) (x : ℕ) (hx : x ∉ U) :
    (H.image (fun C => attach H C x)).card = 2 * U.card - 1 := by
  sorry

theorem enumerate_exactly_once (X : Labels) (r x : ℕ) (xs : List ℕ) (Q : Finset Quartet)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hord : (x :: xs).Nodup) (hset : (x :: xs).toFinset = X.erase r) :
    let output := enumerate (X.erase r) r Q {x} {{x}} xs
    output.Nodup ∧ ∀ H, H ∈ output ↔ Binary (X.erase r) H ∧ ∀ q ∈ Q, displays H q := by
  sorry

theorem delay_calls (X : Labels) (r x : ℕ) (xs : List ℕ) (Q : Finset Quartet)
    (hr : r ∈ X) (hn : 3 ≤ X.card) (hq : ∀ q ∈ Q, q.valid X)
    (hord : (x :: xs).Nodup) (hset : (x :: xs).toFinset = X.erase r)
    (i : ℕ) (before after : List (Option Hierarchy))
    (hseg : trace (X.erase r) r Q {x} {{x}} xs =
      before ++ List.replicate i none ++ after) :
    i ≤ 4 * (X.card + 1)^2 := by
  sorry
end UniqueSupertreeChallenge
