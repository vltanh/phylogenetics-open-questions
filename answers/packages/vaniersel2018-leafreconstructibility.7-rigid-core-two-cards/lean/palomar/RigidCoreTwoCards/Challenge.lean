import Mathlib

-- Independent Challenge from scripts/sync_package.py.
-- BEGIN INDEPENDENT PRELUDE
/-! Finite graph coordinates for raw leaf deletion.

An ordinary undirected edge contributes one to each off-diagonal arc.
A loop contributes two to its diagonal arc. Thus row sums are degrees,
and adding a suppression edge retains parallel-edge multiplicity.
Integer coordinates permit literal subtraction in insertion formulas.
Simplicity requires nonnegative entries.
-/

namespace TwoCard

structure Graph where
  vertices : Finset ℕ
  arc : ℕ → ℕ → ℤ

@[ext] theorem Graph.ext {G H : Graph} (hv : G.vertices = H.vertices)
    (ha : ∀ u v, G.arc u v = H.arc u v) : G = H := by
  cases G with
  | mk vg ag =>
    cases H with
    | mk vh ah =>
      dsimp at hv ha
      cases hv
      have hfun : ag = ah := funext fun u => funext fun v => ha u v
      cases hfun
      rfl

def Supported (G : Graph) : Prop :=
  ∀ u v, u ∉ G.vertices ∨ v ∉ G.vertices → G.arc u v = 0

def Symmetric (G : Graph) : Prop := ∀ u v, G.arc u v = G.arc v u

def Nonnegative (G : Graph) : Prop := ∀ u v, 0 ≤ G.arc u v

def Simple (G : Graph) : Prop :=
  Supported G ∧ Symmetric G ∧
    (∀ u v, 0 ≤ G.arc u v ∧ G.arc u v ≤ 1) ∧
    (∀ u, G.arc u u = 0)

def degree (G : Graph) (u : ℕ) : ℤ := ∑ v ∈ G.vertices, G.arc u v

def delta (u v : ℕ) : ℤ := if u = v then 1 else 0

def edge (a b u v : ℕ) : ℤ := delta u a * delta v b + delta u b * delta v a

def Fresh (G : Graph) (x : ℕ) : Prop := x ∉ G.vertices

def erase (G : Graph) (S : Finset ℕ) : Graph where
  vertices := G.vertices \ S
  arc u v := if u ∈ S ∨ v ∈ S then 0 else G.arc u v

def insertEdge (C : Graph) (a b p x : ℕ) : Graph where
  vertices := C.vertices ∪ {p, x}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p b u v + edge p x u v

def attach (C : Graph) (p x : ℕ) : Graph where
  vertices := insert x C.vertices
  arc u v := C.arc u v + edge p x u v

def rawCard (G : Graph) (x p a b : ℕ) : Graph where
  vertices := (G.vertices.erase x).erase p
  arc u v := (erase G {x, p}).arc u v + edge a b u v

def Leaf (G : Graph) (x p : ℕ) : Prop :=
  x ∈ G.vertices ∧ p ∈ G.vertices ∧ x ≠ p ∧
    ∀ v, G.arc x v = delta v p

/-- Literal primitive neighbourhood, equivalent to degree three in a simple graph. -/
def Triple (G : Graph) (p x a b : ℕ) : Prop :=
  [p, x, a, b].Nodup ∧ {x, a, b} ⊆ G.vertices ∧
    ∀ v, G.arc p v = delta v x + delta v a + delta v b

/-- A binary leaf deletion records only incidences and its raw multigraph card. -/
structure LeafDeletion (G : Graph) (x : ℕ) (C : Graph) where
  parent : ℕ
  left : ℕ
  right : ℕ
  leaf : Leaf G x parent
  triple : Triple G parent x left right
  card : C = rawCard G x parent left right

def mark {G C : Graph} {x : ℕ} (d : LeafDeletion G x C) : Finset ℕ :=
  {d.left, d.right}

/-- Both raw leaf-card rules. Retention is permitted precisely when the
parent has degree at least four. Suppression preserves multiplicities. -/
inductive LeafCard (G : Graph) (x : ℕ) (C : Graph)
  | suppressed (deletion : LeafDeletion G x C)
  | retained (parent : ℕ) (leaf : Leaf G x parent)
      (high_degree : 4 ≤ degree G parent) (card : C = erase G {x})

/-- Explicit finite-vertex graph isomorphism. Unused natural names do not matter. -/
structure Iso (X : Finset ℕ) (G H : Graph) where
  toFun : ℕ → ℕ
  invFun : ℕ → ℕ
  map_vertex : ∀ v ∈ G.vertices, toFun v ∈ H.vertices
  inv_vertex : ∀ v ∈ H.vertices, invFun v ∈ G.vertices
  left_inv : ∀ v ∈ G.vertices, invFun (toFun v) = v
  right_inv : ∀ v ∈ H.vertices, toFun (invFun v) = v
  map_arc : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
    H.arc (toFun u) (toFun v) = G.arc u v
  fix : ∀ x ∈ X, toFun x = x
  inv_fix : ∀ x ∈ X, invFun x = x

def Equivalent (X : Finset ℕ) (G H : Graph) : Prop := Nonempty (Iso X G H)

def Rigid (X : Finset ℕ) (C : Graph) : Prop :=
  ∀ f : Iso X C C, ∀ v ∈ C.vertices, f.toFun v = v

/-- Independent insertions into two different simple-core edges. -/
def separated (C : Graph) (a b c d p q x y : ℕ) : Graph :=
  insertEdge (insertEdge C a b p x) c d q y

/-- Two consecutive parents on one core edge, in the displayed order. -/
def chain (C : Graph) (a b p q x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, q, x, y}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p q u v +
    edge q b u v + edge p x u v + edge q y u v

/-- A binary cherry attached to the middle of a core edge. -/
def cherry (C : Graph) (a b p q x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, q, x, y}
  arc u v := C.arc u v - edge a b u v + edge a q u v + edge q b u v +
    edge q p u v + edge p x u v + edge p y u v

/-- Size-free fourth completion: one degree-four parent for both leaves. -/
def fan (C : Graph) (a b p x y : ℕ) : Graph where
  vertices := C.vertices ∪ {p, x, y}
  arc u v := C.arc u v - edge a b u v + edge a p u v + edge p b u v +
    edge p x u v + edge p y u v

structure EdgeInsertion (C : Graph) (a b p x : ℕ) : Prop where
  a_mem : a ∈ C.vertices
  b_mem : b ∈ C.vertices
  edge_present : C.arc a b = 1
  ends_ne : a ≠ b
  p_fresh : p ∉ C.vertices
  x_fresh : x ∉ C.vertices
  px_ne : p ≠ x

structure TwoInsertions (C : Graph) (a b c d p q x y : ℕ) : Prop where
  first : EdgeInsertion C a b p x
  second : EdgeInsertion C c d q y
  fresh_nodup : [p, q, x, y].Nodup
  edges_ne : ({a, b} : Finset ℕ) ≠ {c, d}

end TwoCard

namespace TwoCard
open scoped BigOperators

structure Pairing (S : Type*) where
  mate : S → S
  involutive : Function.Involutive mate
  noFixed : ∀ s, mate s≠s

def flip {Label : Type*} (t : Label×Bool) : Label×Bool := (t.1,!t.2)

def outerPort : Bool → Fin 4
  | false => 0
  | true => 1

def outer {Core Label : Type*} (t : Label×Bool) : Core⊕(Label×Fin 4) :=
  .inr (t.1,outerPort t.2)

structure RegularSplice (Core Label : Type*) where
  pairing : Pairing (Core⊕(Label×Fin 4))
  pendant : ∀ i, pairing.mate (.inr (i,2))=.inr (i,3)
  outer_core : ∀ t : Label×Bool, ∃ c, pairing.mate (outer t)=.inl c

structure MarkedPairing (Core Label : Type*) where
  pairing : Pairing Core
  ends : (Label×Bool) ↪ Core
  paired : ∀ i, pairing.mate (ends (i,false))=ends (i,true)

abbrev OriginalStubs (Internal Label : Type*) := Label⊕(Internal×Fin 3)

def FreeVertex {Internal Label : Type*} (p : Label↪Internal) :=
  {v : Internal // v∉Set.range p}

noncomputable instance {Internal Label : Type*} [Fintype Internal]
    (p : Label ↪ Internal) : Fintype (FreeVertex p) := by
  classical
  unfold FreeVertex
  infer_instance

abbrev StubCore {Internal Label : Type*} (p : Label↪Internal) :=
  FreeVertex p × Fin 3

def coreStub {Internal Label : Type*} {p : Label↪Internal} (c : StubCore p) :
    OriginalStubs Internal Label := .inr (c.1.1,c.2)

/-- The two remaining parent stubs in increasing order. -/
def remaining (k : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if k=2 then 1 else 2) else (if k=0 then 1 else 0)

structure OriginalAt {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3) where
  pairing : Pairing (OriginalStubs Internal Label)
  leaf_mate : ∀ i, pairing.mate (.inl i)=.inr (p i,κ i)
  outer_core : ∀ t : Label×Bool, ∃ c : StubCore p,
    pairing.mate (.inr (p t.1,remaining (κ t.1) t.2))=coreStub c

/-- The primitive configuration event: leaf stubs have distinct internal
parents, and each of the other two parent stubs meets a nonparent stub. -/
def OriginalEvent {Internal Label : Type*}
    (P : Pairing (OriginalStubs Internal Label)) : Prop :=
  ∃ (p : Label↪Internal) (κ : Label→Fin 3),
    (∀ i, P.mate (.inl i)=.inr (p i,κ i)) ∧
    (∀ t : Label×Bool, ∃ c : StubCore p,
      P.mate (.inr (p t.1,remaining (κ t.1) t.2))=coreStub c)

abbrev OriginalData (Internal Label : Type*) :=
  Σ p : Label↪Internal, Σ κ : Label→Fin 3, OriginalAt p κ

def EdgeRepresentative {Core : Type*} [LinearOrder Core] (Q : Pairing Core) :=
  {c : Core // c<Q.mate c}

def FixedMarks {Core : Type*} (Q : Pairing Core) (Label : Type*) :=
  {ends : (Label×Bool) ↪ Core //
    ∀ i, Q.mate (ends (i,false))=ends (i,true)}

abbrev CanonicalCore (Internal Label : Type*) :=
  Fin (Nat.card Internal-Nat.card Label) × Fin 3

abbrev ParentChoices (Internal Label : Type*) :=
  (Label↪Internal) × (Label→Fin 3)

/-- Subdivide each selected generator edge once and attach its named leaf. -/
def decorate (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) : Graph where
  vertices := C.vertices ∪ S ∪ S.image p
  arc u v := C.arc u v + ∑ x ∈ S,
    (-edge (a x) (b x) u v + edge (a x) (p x) u v +
      edge (p x) (b x) u v + edge (p x) x u v)

/-- Primitive endpoint and name conditions. In particular, rigidity and
reconstruction of the decorated graphs are not hypotheses. -/
structure DecorationGeometry (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) : Prop where
  insertion : ∀ x ∈ S, EdgeInsertion C (a x) (b x) (p x) x
  parents_injective : ∀ x ∈ S, ∀ y ∈ S, p x=p y → x=y
  parents_labels : ∀ x ∈ S, ∀ y ∈ S, p x≠y
  edges_distinct : ∀ x ∈ S, ∀ y ∈ S, x≠y →
    ({a x,b x} : Finset ℕ) ≠ {a y,b y}


def generatorEdges (C : Graph) : Finset (ℕ × ℕ) :=
  (C.vertices.product C.vertices).filter (fun e => e.1<e.2 ∧ C.arc e.1 e.2=1)


noncomputable def pairingGraph {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) : Graph := by
  classical
  exact
    { vertices := Finset.univ.image owner
      arc u v := ∑ s : Stub, delta u (owner s)*delta v (owner (P.mate s)) }

def spliceOwner {Core Label : Type*}
    (owner : Core→ℕ) (parent leaf : Label→ℕ) : Core⊕(Label×Fin 4) → ℕ
  | .inl c => owner c
  | .inr (i,k) => if k=3 then leaf i else parent i

noncomputable def markedName {Core : Type*} (S : Finset ℕ)
    (M : MarkedPairing Core S) (owner : Core→ℕ) (b : Bool) (x : ℕ) : ℕ := by
  classical
  exact if h : x∈S then owner (M.ends (⟨x,h⟩,b)) else 0

noncomputable def parentName {Internal : Type*} (S : Finset ℕ)
    (p : S↪Internal) (internalName : Internal→ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : x∈S then internalName (p ⟨x,h⟩) else 0

def originalOwner {Internal Label : Type*}
    (internalName : Internal→ℕ) (leafName : Label→ℕ) :
    OriginalStubs Internal Label → ℕ
  | .inl i => leafName i
  | .inr (v,_) => internalName v

def MarkedDefect {Core Label : Type*} [Fintype Core]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (i : Label) : Prop :=
  owner (M.ends (i,false))=owner (M.ends (i,true)) ∨
    2≤(pairingGraph M.pairing owner).arc
      (owner (M.ends (i,false))) (owner (M.ends (i,true)))

-- Coordinate-definition well-formedness helpers.
section Coordinates

variable {Core : Type*} [LinearOrder Core] (Q : Pairing Core)

theorem reverse_less (c : Core) (h : ¬c<Q.mate c) : Q.mate c<c :=
  lt_of_le_of_ne (le_of_not_gt h) (Q.noFixed c)

def edgeEndpoint (e : EdgeRepresentative Q) (b : Bool) : Core :=
  if b then Q.mate e.1 else e.1

@[simp] theorem mate_edgeEndpoint (e : EdgeRepresentative Q) (b : Bool) :
    Q.mate (edgeEndpoint Q e b)=edgeEndpoint Q e (!b) := by
  cases b <;> simp [edgeEndpoint,Q.involutive _]

/-- Every actual paired stub is a canonical edge representative and one bit. -/
noncomputable def pairingCoordinates : Core ≃ EdgeRepresentative Q × Bool where
  toFun c := if h : c<Q.mate c then (⟨c,h⟩,false)
    else (⟨Q.mate c,by simpa only [Q.involutive _] using reverse_less Q c h⟩,true)
  invFun p := edgeEndpoint Q p.1 p.2
  left_inv c := by
    by_cases h : c<Q.mate c
    · simp [h,edgeEndpoint]
    · simp [h,edgeEndpoint,Q.involutive _]
  right_inv p := by
    rcases p with ⟨e,b⟩
    cases b
    · simp [edgeEndpoint,e.2] <;> rfl
    · simp [edgeEndpoint,Q.involutive _,not_lt_of_ge e.2.le]; rfl

@[simp] theorem coordinates_endpoint (e : EdgeRepresentative Q) (b : Bool) :
    pairingCoordinates Q (edgeEndpoint Q e b)=(e,b) :=
  (pairingCoordinates Q).apply_symm_apply (e,b)

theorem endpoint_injective :
    Function.Injective (fun p : EdgeRepresentative Q×Bool => edgeEndpoint Q p.1 p.2) :=
  (pairingCoordinates Q).symm.injective

theorem coordinates_mate (c : Core) :
    pairingCoordinates Q (Q.mate c)=
      ((pairingCoordinates Q c).1,!(pairingCoordinates Q c).2) := by
  have hc : edgeEndpoint Q (pairingCoordinates Q c).1 (pairingCoordinates Q c).2=c :=
    (pairingCoordinates Q).symm_apply_apply c
  calc
    pairingCoordinates Q (Q.mate c)=
        pairingCoordinates Q (Q.mate
          (edgeEndpoint Q (pairingCoordinates Q c).1 (pairingCoordinates Q c).2)) := by rw [hc]
    _ = pairingCoordinates Q
        (edgeEndpoint Q (pairingCoordinates Q c).1 (!(pairingCoordinates Q c).2)) := by
      rw [mate_edgeEndpoint]
    _ = _ := coordinates_endpoint Q _ _

theorem same_representative {c d : Core}
    (h : (pairingCoordinates Q c).1=(pairingCoordinates Q d).1) :
    c=d ∨ c=Q.mate d := by
  by_cases hb : (pairingCoordinates Q c).2=(pairingCoordinates Q d).2
  · left
    exact (pairingCoordinates Q).injective (Prod.ext h hb)
  · right
    apply (pairingCoordinates Q).injective
    rw [coordinates_mate]
    refine Prod.ext h ?_
    cases hc : (pairingCoordinates Q c).2 <;>
      cases hd : (pairingCoordinates Q d).2 <;> simp_all

end Coordinates

section Markings

variable {Core Label : Type*} [LinearOrder Core] (Q : Pairing Core)

noncomputable def markedRepresentatives (M : FixedMarks Q Label) : Label ↪ EdgeRepresentative Q where
  toFun i := (pairingCoordinates Q (M.1 (i,false))).1
  inj' := by
    intro i j h
    rcases same_representative Q h with he | he
    · exact congrArg Prod.fst (M.1.injective he)
    · rw [M.2 j] at he
      have hh := congrArg Prod.snd (M.1.injective he)
      cases hh

noncomputable def markedOrientation (M : FixedMarks Q Label) : Label → Bool :=
  fun i => (pairingCoordinates Q (M.1 (i,false))).2

end Markings

noncomputable def finiteProbability {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {ω : Ω // P ω} : ℝ) / (Nat.card Ω : ℝ)

def MarkHit {Core Label : Type*} [LinearOrder Core]
    (Q : Pairing Core) (D : Finset (EdgeRepresentative Q))
    (M : FixedMarks Q Label) : Prop :=
  ∃ i, markedRepresentatives Q M i ∈ D

def JointMarkHit {Core Label : Type*} [LinearOrder Core]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q))
    (M : MarkedPairing Core Label) : Prop :=
  MarkHit M.pairing (D M.pairing) ⟨M.ends, M.paired⟩

abbrev OrbitSpace (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

def classOf (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (x : X) : OrbitSpace G X := Quotient.mk _ x

noncomputable def stabilizerSize (G : Type*) {X : Type*}
    [Group G] [MulAction G X] (x : X) : ℕ :=
  Nat.card (MulAction.stabilizer G x)

noncomputable def labelledBadProbability (G X : Type*)
    [Group G] [MulAction G X] [Fintype X]
    (bad : OrbitSpace G X → Prop) : ℝ := by
  classical
  exact (∑ x : X, if bad (classOf G x) then (1 : ℝ) else 0) /
    (Fintype.card X : ℝ)

noncomputable def orbitBadProbability (G X : Type*)
    [Group G] [MulAction G X] [Fintype (OrbitSpace G X)]
    (bad : OrbitSpace G X → Prop) : ℝ := by
  classical
  exact (∑ q : OrbitSpace G X, if bad q then (1 : ℝ) else 0) /
    (Fintype.card (OrbitSpace G X) : ℝ)

noncomputable def meanStabilizerExcess (G X : Type*)
    [Group G] [MulAction G X] [Fintype X] : ℝ :=
  (∑ x : X, ((stabilizerSize G x : ℝ)-1)) / (Fintype.card X : ℝ)

abbrev InternalPerm (V S : Finset ℕ) := Equiv.Perm ↥(V \ S)

def relabel {V S : Finset ℕ} (p : InternalPerm V S) (G : Graph) : Graph where
  vertices := G.vertices
  arc i j := G.arc ((Equiv.Perm.ofSubtype p)⁻¹ i) ((Equiv.Perm.ofSubtype p)⁻¹ j)

inductive Built : Finset ℕ → Graph → Prop
  | base {C : Graph} (hc : Simple C) (hr : Rigid ∅ C) : Built ∅ C
  | step {C : Graph} {S : Finset ℕ} {a b p x : ℕ} (hist : Built S C)
      (ins : EdgeInsertion C a b p x) : Built (insert x S) (insertEdge C a b p x)

def SeparatedHistory (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ (Y : Finset ℕ) (C : Graph) (a b c d p q x y : ℕ), Built Y C ∧
    TwoInsertions C a b c d p q x y ∧ S = insert x (insert y Y) ∧
    D = insertEdge (insertEdge C c d q y) a b p x

def Determines (S : Finset ℕ) (D : Graph) (x y : ℕ) : Prop :=
  ∃ A B : Graph, Nonempty (LeafDeletion D x A) ∧ Nonempty (LeafDeletion D y B) ∧
    ∀ G A' B' : Graph, Simple G → Simple A' → Simple B' →
      LeafCard G x A' → LeafCard G y B' →
      Iso (S.erase x) A' A → Iso (S.erase y) B' B → Equivalent S G D

def HasPair (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Determines S D x y

def DistinctMarks (S : Finset ℕ) (D : Graph) : Prop :=
  ∃ (C : Graph) (a b p : ℕ → ℕ), Simple C ∧ Rigid ∅ C ∧
    DecorationGeometry C S a b p ∧ S.card < (generatorEdges C).card ∧
    D = decorate C S a b p

def EveryPair (S : Finset ℕ) (D : Graph) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Determines S D x y) ∧
  (∀ x ∈ S, ∃ H A : Graph, Simple H ∧ H.vertices = D.vertices ∧
    Nonempty (LeafDeletion D x A) ∧ Nonempty (LeafDeletion H x A) ∧ ¬ Equivalent S D H)

noncomputable def freq (F : Finset Graph) (P : Graph → Prop) : ℝ := by
  classical
  exact ((F.filter P).card : ℝ) / (F.card : ℝ)

abbrev Placement (S : Finset ℕ) (M : ℕ) := ↥S ↪ Fin M

def Stock (S : Finset ℕ) (B F : Finset Graph) (M : ℕ) : Prop :=
  ∃ a b p : ↥B → Placement S M → ℕ → ℕ,
    (∀ C D : ↥B, Equivalent ∅ C D → C = D) ∧
    (∀ C : ↥B, Simple C ∧ Rigid ∅ C ∧ (generatorEdges C).card = M) ∧
    (∀ (C : ↥B) e, DecorationGeometry C S (a C e) (b C e) (p C e)) ∧
    (∀ (C : ↥B) e e', (∀ x ∈ S, ({a C e x, b C e x} : Finset ℕ) =
      {a C e' x, b C e' x}) → e = e') ∧
    (∀ (C : ↥B) e, decorate C S (a C e) (b C e) (p C e) ∈ F)

noncomputable def correction (l n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range l,
    (6 * (2 + ((i:ℝ)+1)/n) * (3 - (i:ℝ)/n)) /
      ((6 + (4*(i:ℝ)+1)/n) * (6 + (4*(i:ℝ)+3)/n))

end TwoCard
-- END INDEPENDENT PRELUDE

namespace RigidCoreTwoCardsChallenge

open TwoCard
open scoped BigOperators

section

theorem restore_leaf {G : Graph} {x p : ℕ} (hs : Symmetric G)
    (h : Leaf G x p) : G = attach (erase G {x}) p x := by
  sorry

end

section

theorem binary_inverse {G C : Graph} {x : ℕ} (hs : Symmetric G)
    (d : LeafDeletion G x C) :
    G = insertEdge C d.left d.right d.parent x := by
  sorry

end

section

theorem simple_card_insertion {G C : Graph} {x : ℕ}
    (hg : Simple G) (hc : Simple C) (d : LeafDeletion G x C) :
    EdgeInsertion C d.left d.right d.parent x := by
  sorry

end

section

theorem rigid_two_card_size_free {Y : Finset ℕ} {C G A B : Graph}
    {a b c d p q x y : ℕ}
    (hc : Simple C) (hr : Rigid Y C) (hY : Y ⊆ C.vertices)
    (g : TwoInsertions C a b c d p q x y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (insert y Y) A (insertEdge C c d q y))
    (fy : Iso (insert x Y) B (insertEdge C a b p x)) :
    Equivalent (insert x (insert y Y)) G
      (insertEdge (insertEdge C c d q y) a b p x) := by
  sorry

end

section

theorem decoration_simple {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Simple (decorate C T a b p) := by
  sorry

end

section

theorem decoration_rigid {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Rigid T (decorate C T a b p) := by
  sorry

end

section

theorem decoration_raw_card_exists {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} (hc : Simple C) (g : DecorationGeometry C S a b p)
    (x : ℕ) (hx : x ∈ S) :
    Nonempty (LeafDeletion (decorate C S a b p) x
      (decorate C (S.erase x) a b p)) := by
  sorry

end

section

theorem asymmetric_generator_two_cards {C G A B : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} {x y : ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (hx : x∈S) (hy : y∈S) (hxy : x≠y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (S.erase x) A (decorate C (S.erase x) a b p))
    (fy : Iso (S.erase y) B (decorate C (S.erase y) a b p)) :
    Equivalent S G (decorate C S a b p) := by
  sorry

end

section

theorem asymmetric_generator_no_single_card {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (he : S.card<(generatorEdges C).card) :
    ∀ x∈S, ∃ H : Graph, Simple H ∧
      H.vertices=(decorate C S a b p).vertices ∧
      Nonempty (LeafDeletion H x (decorate C (S.erase x) a b p)) ∧
      ¬ Equivalent S (decorate C S a b p) H := by
  sorry

end

section

theorem regular_splice_bijection (Core Label : Type*) :
    Nonempty (RegularSplice Core Label ≃ MarkedPairing Core Label) := by
  sorry

end

section

theorem original_pairing_bijection (Internal Label : Type*) :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        Σ p : Label↪Internal, Σ _κ : Label→Fin 3, MarkedPairing (StubCore p) Label) := by
  sorry

end

section
variable {Core Label : Type*} [LinearOrder Core] [Fintype Core] [Fintype Label]

theorem marked_edge_count (Q : Pairing Core) :
    Nat.card (FixedMarks Q Label)=
      (Nat.card Core/2).descFactorial (Nat.card Label)*2^(Nat.card Label) := by
  sorry

end

section

theorem original_canonical_bijection (Internal Label : Type*)
    [Fintype Internal] [Fintype Label] :
    Nonempty
      ({P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} ≃
        ParentChoices Internal Label × MarkedPairing (CanonicalCore Internal Label) Label) := by
  sorry

end

section

theorem original_event_count (Internal Label : Type*) [Fintype Internal] [Fintype Label] :
    Nat.card {P : Pairing (OriginalStubs Internal Label) // OriginalEvent P} =
      (Nat.card Internal).descFactorial (Nat.card Label)*3^(Nat.card Label)*
        Nat.card (Pairing (CanonicalCore Internal Label))*
        ((3*(Nat.card Internal-Nat.card Label)/2).descFactorial (Nat.card Label)*
          2^(Nat.card Label)) := by
  sorry

end

section

theorem primitive_configuration_graph {Internal : Type*} [Fintype Internal]
    [DecidableEq Internal] (S : Finset ℕ)
    (P : Pairing (OriginalStubs Internal S)) (hE : OriginalEvent P)
    (internalName : Internal ↪ ℕ) :
    ∃ (p : S ↪ Internal) (M : MarkedPairing (StubCore p) S),
      pairingGraph P (originalOwner internalName (fun i : S => i.1)) =
        decorate (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) S
          (markedName S M (fun c : StubCore p => internalName c.1.1) false)
          (markedName S M (fun c : StubCore p => internalName c.1.1) true)
          (parentName S p internalName) ∧
      (Simple (pairingGraph P (originalOwner internalName (fun i : S => i.1))) →
        ¬ Simple (pairingGraph M.pairing (fun c : StubCore p => internalName c.1.1)) →
        ∃ i, MarkedDefect M (fun c : StubCore p => internalName c.1.1) i) := by
  sorry

end

section

theorem fixed_mark_hit_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label]
    (Q : Pairing Core) (D : Finset (EdgeRepresentative Q)) :
    finiteProbability (MarkHit (Label := Label) Q D) ≤
      (Nat.card Label : ℝ) * (D.card : ℝ) / (Nat.card Core / 2 : ℕ) := by
  sorry

end

section

theorem joint_mark_probability_eq {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) =
      (∑ Q : Pairing Core, finiteProbability (MarkHit (Label := Label) Q (D Q))) /
        (Nat.card (Pairing Core) : ℝ) := by
  sorry

end

section

theorem joint_mark_probability_le {Core Label : Type*}
    [LinearOrder Core] [Fintype Core] [Fintype Label] [Fintype (Pairing Core)]
    (D : ∀ Q : Pairing Core, Finset (EdgeRepresentative Q)) :
    finiteProbability (JointMarkHit (Label := Label) D) ≤
      (Nat.card Label : ℝ) / (Nat.card Core / 2 : ℕ) *
        ((∑ Q : Pairing Core, ((D Q).card : ℝ)) / (Nat.card (Pairing Core) : ℝ)) := by
  sorry

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]

theorem stabilizer_weighted_sum (f : OrbitSpace G X → ℝ) :
    (∑ x : X, (stabilizerSize G x : ℝ)*f (classOf G x)) =
      (Fintype.card G : ℝ)*∑ q : OrbitSpace G X, f q := by
  sorry

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]
variable [Nonempty X]

open scoped Classical in
theorem orbit_bad_probability_identity (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad =
      (∑ x : X, if bad (classOf G x) then (stabilizerSize G x : ℝ) else 0) /
        (∑ x : X, (stabilizerSize G x : ℝ)) := by
  sorry

end

section
variable (G X : Type*) [Group G] [MulAction G X]
  [Fintype G] [Fintype X] [Fintype (OrbitSpace G X)]
variable [Nonempty X]

theorem orbit_bad_probability_le (bad : OrbitSpace G X → Prop) :
    orbitBadProbability G X bad ≤ labelledBadProbability G X bad +
      meanStabilizerExcess G X := by
  sorry

end

section

theorem orbit_probability_tendsto_zero
    (G X : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, MulAction (G n) (X n)]
    [∀ n, Fintype (G n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)]
    [∀ n, Fintype (OrbitSpace (G n) (X n))]
    (bad : ∀ n, OrbitSpace (G n) (X n) → Prop)
    (hl : Filter.Tendsto
      (fun n => labelledBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0))
    (ha : Filter.Tendsto
      (fun n => meanStabilizerExcess (G n) (X n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => orbitBadProbability (G n) (X n) (bad n))
      Filter.atTop (nhds 0) := by
  sorry

end

section
open Filter
open scoped Classical

theorem internal_vertex {V S : Finset ℕ} (p : InternalPerm V S) (v : ℕ) (hv : v ∈ V) :
    Equiv.Perm.ofSubtype p v ∈ V := by
  sorry

end

section
open Filter
open scoped Classical

theorem internal_iso {G H : Graph} {V S : Finset ℕ}
    (hg : G.vertices = V) (hh : H.vertices = V)
    (hs : Supported G) (ht : Supported H) :
    Equivalent S G H ↔ ∃ p : InternalPerm V S, relabel p G = H := by
  sorry

end

section
open Filter
open scoped Classical

theorem network_action (V S : Finset ℕ) (F : Finset Graph)
    (hmem : ∀ G ∈ F, G.vertices = V ∧ Supported G)
    (hc : ∀ p : InternalPerm V S, ∀ G ∈ F, relabel p G ∈ F) :
    ∃ _act : MulAction (InternalPerm V S) ↥F,
      (∀ p : InternalPerm V S, ∀ G : ↥F, (p • G : ↥F).val = relabel p G) ∧
      (∀ G H : ↥F, classOf (InternalPerm V S) G = classOf (InternalPerm V S) H ↔
        Equivalent S G H) ∧
      (∀ G : ↥F, ∀ p : InternalPerm V S,
        p ∈ MulAction.stabilizer (InternalPerm V S) G ↔ relabel p G = G.val) := by
  sorry

end

section
open Filter
open scoped Classical

theorem built_rigid {S : Finset ℕ} {D : Graph} (h : Built S D) :
    Simple D ∧ Rigid S D ∧ S ⊆ D.vertices := by
  sorry

end

section
open Filter
open scoped Classical

theorem separated_reconstructs {S : Finset ℕ} {D : Graph} (h : SeparatedHistory S D) :
    HasPair S D := by
  sorry

end

section
open Filter
open scoped Classical

theorem distinct_reconstructs {S : Finset ℕ} {D : Graph} (h : DistinctMarks S D) :
    EveryPair S D := by
  sorry

end

section
open Filter
open scoped Classical

theorem frequency_mono (F : Finset Graph) {P Q : Graph → Prop}
    (h : ∀ G ∈ F, P G → Q G) : freq F P ≤ freq F Q := by
  sorry

end

section
open Filter
open scoped Classical

theorem frequency_bound (F : Finset Graph) (P : Graph → Prop) :
    0 ≤ freq F P ∧ freq F P ≤ 1 := by
  sorry

end

section
open Filter
open scoped Classical

theorem distinguish_marks {C D : Graph} {S : Finset ℕ} {a b p c d q : ℕ → ℕ}
    (hc : Simple C) (hd : Simple D) (g : DecorationGeometry C S a b p)
    (g' : DecorationGeometry D S c d q) (T : Finset ℕ) (ht : T ⊆ S)
    (f : Iso T (decorate C T a b p) (decorate D T c d q)) :
    ∃ σ : Iso ∅ C D, (∀ i, σ.toFun i = f.toFun i) ∧
      ∀ x ∈ T, ({a x, b x} : Finset ℕ).image σ.toFun = {c x, d x} := by
  sorry

end

section
open Filter
open scoped Classical

theorem placement_count {S : Finset ℕ} {B F : Finset Graph} {M : ℕ}
    (s : Stock S B F M) (hl : S.card < M) :
    B.card * M.descFactorial S.card ≤
      (F.filter (EveryPair S)).card := by
  sorry

end

section
open Filter
open scoped Classical

theorem correction_limit (l : ℕ) :
    Tendsto (correction l) atTop (nhds 1) := by
  sorry

end

section
open Filter
open scoped Classical

theorem fixed_leaf_limit (S : Finset ℕ) (B F : ℕ → Finset Graph)
    (W a b : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : Tendsto a atTop (nhds c)) (hb : Tendsto b atTop (nhds c))
    (hs : ∀ᶠ n in atTop, Stock S (B n) (F n) (3*n))
    (hl : ∀ᶠ n in atTop, a n * correction S.card n * W n ≤
      ((B n).card : ℝ) * (3*n).descFactorial S.card)
    (hu : ∀ᶠ n in atTop, ((F n).card : ℝ) ≤ b n * W n)
    (hn : ∀ᶠ n in atTop, (F n).Nonempty) :
    Tendsto (fun n => freq (F n) (EveryPair S)) atTop (nhds 1) := by
  sorry

end

section
open Filter
open scoped Classical

theorem parallel_penalty (M l : ℝ) (hM : 0 < M) (hl : 3 ≤ l) :
    2*l / (M+l-1+l*(l-1)/2) ≤ 2 / Real.sqrt M := by
  sorry

end

section
open Filter
open scoped Classical

theorem joint_bound (M l N B A T R H : ℝ)
    (hM : 0 < M) (hl : 3 ≤ l) (hn : 0 < N) (ha : 0 < A) (ht : 0 < T)
    (hr : 0 ≤ R) (hh : 0 ≤ H)
    (hu : B ≤ R*T + H*T*(2*l/(M+l-1)))
    (hd : A*T*(1+l*(l-1)/(2*(M+l-1))) ≤ N) :
    B / N ≤ R / A + H / A * (2 / Real.sqrt M) := by
  sorry

end

section
open Filter
open scoped Classical

theorem joint_limit (M l N B A T R H : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop) (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ l i ∧ 0 < N i ∧ 0 < A i ∧ 0 < T i ∧
      0 ≤ R i ∧ 0 ≤ H i ∧ 0 ≤ B i)
    (hu : ∀ᶠ i in atTop, B i ≤ R i*T i + H i*T i*(2*l i/(M i+l i-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*(1+l i*(l i-1)/(2*(M i+l i-1))) ≤ N i) :
    Tendsto (fun i => B i / N i) atTop (nhds 0) := by
  sorry

end

section
open Filter
open scoped Classical

theorem side_count (l M : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ M) :
    (M+l-1).descFactorial l = (M+l-1)*(M+l-2).descFactorial (l-1) := by
  sorry

end

section
open Filter
open scoped Classical

theorem joint_reconstruction (S : ℕ → Finset ℕ) (F : ℕ → Finset Graph)
    (D : ℕ → Graph → Prop) (M A R H T : ℕ → ℝ) (K : ℝ)
    (hm : Tendsto M atTop atTop)
    (hr : Tendsto (fun i => R i / A i) atTop (nhds 0))
    (hh : ∀ᶠ i in atTop, H i / A i ≤ K)
    (hp : ∀ᶠ i in atTop, 3 ≤ ((S i).card : ℝ) ∧ (F i).Nonempty ∧
      0 < A i ∧ 0 < T i ∧ 0 ≤ R i ∧ 0 ≤ H i)
    (hu : ∀ᶠ i in atTop,
      (((F i).filter (fun G => ¬(D i G ∨ SeparatedHistory (S i) G))).card : ℝ)
        ≤ R i*T i + H i*T i*(2*(S i).card/(M i+(S i).card-1)))
    (hd : ∀ᶠ i in atTop, A i*T i*
      (1+((S i).card : ℝ)*((S i).card-1)/(2*(M i+(S i).card-1))) ≤ (F i).card) :
    Tendsto (fun i => freq (F i) (fun G => D i G ∨ HasPair (S i) G)) atTop (nhds 1) := by
  sorry

end

end RigidCoreTwoCardsChallenge
