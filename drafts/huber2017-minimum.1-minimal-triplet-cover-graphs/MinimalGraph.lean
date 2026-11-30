module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-! Inclusion-minimal triplet covers, presented as a test on the input graph
alone. Root an unrooted tree at a fixed labelled pendant edge and keep the
binary tree on the other side of that edge. -/
@[expose] public section
namespace MinimalGraph
variable {X : Type*} [DecidableEq X]

/-- An unordered cord is represented by its two-element set of endpoints. -/
abbrev Cord (X : Type*) := Finset X
abbrev EdgeSet (X : Type*) := Finset (Cord X)
abbrev Row (X : Type*) := Finset (EdgeSet X)

/-- All triangle edge sets with one leaf in each part. -/
def triangles (A B C : Finset X) : Row X :=
  (A ×ˢ (B ×ˢ C)).image fun (a,b,c) => {{a,b}, {a,c}, {b,c}}

def Supported (E : EdgeSet X) (r : Row X) := ∃ w ∈ r, w ⊆ E

def essential (E : EdgeSet X) (r : Row X) : EdgeSet X :=
  E.filter fun e => ∀ w ∈ r, w ⊆ E → e ∈ w

def Cover (E : EdgeSet X) (rows : List (Row X)) : Prop :=
  ∀ r ∈ rows, Supported E r

def Minimal (E : EdgeSet X) (rows : List (Row X)) : Prop :=
  Cover E rows ∧ ∀ D ⊆ E, Cover D rows → E ⊆ D

def certificates (E : EdgeSet X) (rows : List (Row X)) : EdgeSet X :=
  rows.toFinset.biUnion (essential E)

theorem minimal_iff (E : EdgeSet X) (rows : List (Row X)) :
    Minimal E rows ↔ Cover E rows ∧ certificates E rows = E := by
  classical
  have sub : certificates E rows ⊆ E := by
    intro e he
    obtain ⟨r, _, h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp h).1
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hc, Finset.Subset.antisymm sub ?_⟩
    intro e he
    by_contra hn
    have erased : Cover (E.erase e) rows := by
      intro r hr
      by_contra lack
      apply hn
      apply Finset.mem_biUnion.mpr
      refine ⟨r, List.mem_toFinset.mpr hr, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      intro w hw hsub
      by_contra hnot
      exact lack ⟨w, hw, fun f hf => Finset.mem_erase.mpr
        ⟨fun h => hnot (h ▸ hf), hsub hf⟩⟩
    have := hm (E.erase e) (Finset.erase_subset e E) erased he
    simp at this
  · rintro ⟨hc, heq⟩
    refine ⟨hc, ?_⟩
    intro D subD coverD e he
    have hcert : e ∈ certificates E rows := heq.symm ▸ he
    obtain ⟨r, hr, he'⟩ := Finset.mem_biUnion.mp hcert
    obtain ⟨w, hw, hD⟩ := coverD r (List.mem_toFinset.mp hr)
    exact hD ((Finset.mem_filter.mp he').2 w hw (hD.trans subD))

inductive Shape (X : Type*) where
  | leaf : X → Shape X
  | fork : Shape X → Shape X → Shape X

def leaves : Shape X → Finset X
  | .leaf x => {x}
  | .fork a b => leaves a ∪ leaves b

def Proper : Shape X → Prop
  | .leaf _ => True
  | .fork a b => Proper a ∧ Proper b ∧ Disjoint (leaves a) (leaves b)

def height : Shape X → Nat
  | .leaf _ => 0
  | .fork a b => max (height a) (height b) + 1

theorem leaves_nonempty (t : Shape X) : (leaves t).Nonempty := by
  induction t with
  | leaf x => exact ⟨x, by simp [leaves]⟩
  | fork a b ha _ => exact ha.mono Finset.subset_union_left

theorem height_lt_card (t : Shape X) (h : Proper t) : height t < (leaves t).card := by
  induction t with
  | leaf x => simp [height, leaves]
  | fork a b ia ib =>
    obtain ⟨ha, hb, dis⟩ := h
    specialize ia ha
    specialize ib hb
    rw [leaves, Finset.card_union_of_disjoint dis, height]
    omega

def forkRow (U A B : Finset X) := triangles A B (U \ (A ∪ B))

def rows (U : Finset X) : Shape X → List (Row X)
  | .leaf _ => []
  | .fork a b => forkRow U (leaves a) (leaves b) :: (rows U a ++ rows U b)

private theorem cover_fork (E : EdgeSet X) (U : Finset X) (a b : Shape X) :
    Cover E (rows U (.fork a b)) ↔
    Supported E (forkRow U (leaves a) (leaves b)) ∧
    Cover E (rows U a) ∧ Cover E (rows U b) := by
  simp [Cover, rows, or_imp, forall_and]

private theorem cert_fork (E : EdgeSet X) (U : Finset X) (a b : Shape X) :
    certificates E (rows U (.fork a b)) =
    essential E (forkRow U (leaves a) (leaves b)) ∪
    (certificates E (rows U a) ∪ certificates E (rows U b)) := by
  ext e
  simp [certificates, rows, or_and_right, exists_or]

/-- Subset recursion indexed by height. The child sets and masks range over
subsets of the finite input and never over trees. -/
def Accept (E : EdgeSet X) (U : Finset X) : Nat → Finset X → EdgeSet X → Prop
  | 0, S, M => (∃ x ∈ S, S = {x}) ∧ M = ∅
  | h+1, S, M =>
    ((∃ x ∈ S, S = {x}) ∧ M = ∅) ∨
    ∃ A ∈ S.powerset, ∃ B ∈ S.powerset,
      Disjoint A B ∧ A ∪ B = S ∧ Supported E (forkRow U A B) ∧
      ∃ L ∈ E.powerset, ∃ R ∈ E.powerset,
        Accept E U h A L ∧ Accept E U h B R ∧
          M = essential E (forkRow U A B) ∪ (L ∪ R)

/-- Executable finite search without any decidability oracle. -/
def acceptDecidable (E : EdgeSet X) (U : Finset X) :
    (h : Nat) → (S : Finset X) → (M : EdgeSet X) → Decidable (Accept E U h S M)
  | 0, _, _ => by unfold Accept; infer_instance
  | h + 1, S, M => by
    letI previous (A : Finset X) (L : EdgeSet X) := acceptDecidable E U h A L
    unfold Accept Supported
    infer_instance

private theorem cert_subset (E : EdgeSet X) (rs : List (Row X)) :
    certificates E rs ⊆ E := by
  intro e he
  obtain ⟨r, _, h⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp h).1

private theorem leaf_sound (E : EdgeSet X) (U S : Finset X) (M : EdgeSet X) (h : Nat)
    (hl : (∃ x ∈ S, S = {x}) ∧ M = ∅) :
    ∃ t : Shape X, Proper t ∧ leaves t = S ∧ height t ≤ h ∧
        Cover E (rows U t) ∧ M = certificates E (rows U t) := by
  obtain ⟨⟨x, _, rfl⟩, rfl⟩ := hl
  exact ⟨.leaf x, trivial, rfl, Nat.zero_le _, by simp [rows, Cover],
    by simp [rows, certificates]⟩

theorem accept_iff (E : EdgeSet X) (U S : Finset X) (M : EdgeSet X) (h : Nat) :
    Accept E U h S M ↔
    ∃ t : Shape X, Proper t ∧ leaves t = S ∧ height t ≤ h ∧
        Cover E (rows U t) ∧ M = certificates E (rows U t) := by
  induction h generalizing S M with
  | zero =>
    constructor
    · exact leaf_sound _ _ _ _ _
    · rintro ⟨t, _, rfl, ht, _, rfl⟩
      cases t with
      | leaf x => exact ⟨⟨x, by simp [leaves], rfl⟩, by simp [rows, certificates]⟩
      | fork a b => simp [height] at ht
  | succ h ih =>
    constructor
    · rintro (hl | ⟨A, _, B, _, hdis, rfl, hrow, L, _, R, _, hL, hR, rfl⟩)
      · exact leaf_sound _ _ _ _ _ hl
      · obtain ⟨a, ha, rfl, hHa, hCa, rfl⟩ := (ih _ _).1 hL
        obtain ⟨b, hb, rfl, hHb, hCb, rfl⟩ := (ih _ _).1 hR
        refine ⟨.fork a b, ⟨ha, hb, hdis⟩, rfl, ?_,
          (cover_fork ..).2 ⟨hrow, hCa, hCb⟩, (cert_fork ..).symm⟩
        simp [height, hHa, hHb]
    · rintro ⟨t, ht, rfl, hH, hC, rfl⟩
      cases t with
      | leaf x => exact Or.inl ⟨⟨x, by simp [leaves], rfl⟩, by simp [rows, certificates]⟩
      | fork a b =>
        obtain ⟨ha, hb, hdis⟩ := ht
        obtain ⟨hrow, hCa, hCb⟩ := (cover_fork ..).1 hC
        have hs : height a ≤ h ∧ height b ≤ h := by simpa [height] using hH
        refine Or.inr ⟨leaves a, Finset.mem_powerset.mpr Finset.subset_union_left,
          leaves b, Finset.mem_powerset.mpr Finset.subset_union_right,
          hdis, rfl, hrow, _, Finset.mem_powerset.mpr (cert_subset E (rows U a)),
          _, Finset.mem_powerset.mpr (cert_subset E (rows U b)), ?_, ?_, cert_fork ..⟩
        · exact (ih _ _).2 ⟨a, ha, rfl, hs.1, hCa, rfl⟩
        · exact (ih _ _).2 ⟨b, hb, rfl, hs.2, hCb, rfl⟩

/-- A simple graph on the specified taxa is presented by its two-element cords. -/
structure Graph (X : Type*) [DecidableEq X] where
  taxa : Finset X
  edges : EdgeSet X
  valid : ∀ e ∈ edges, e ∈ taxa.powersetCard 2

/-- A realisation is an unrooted binary tree with the specified pendant leaf
r adjoined to the root. Properness ensures every other label occurs once.
The edge set must be a cover and have no smaller covering subset. -/
def Realizes (G : Graph X) (r : X) : Prop :=
  ∃ t : Shape X, Proper t ∧ leaves t = G.taxa.erase r ∧ Minimal G.edges (rows G.taxa t)

/-- Graph-only recognition of minimal triplet-cover graphs. -/
theorem realization_iff (G : Graph X) (r : X) (_hr : r ∈ G.taxa) (_hn : 3 ≤ G.taxa.card) :
    Realizes G r ↔ Accept G.edges G.taxa G.taxa.card (G.taxa.erase r) G.edges := by
  constructor
  · rintro ⟨t, ht, hS, hm⟩
    obtain ⟨hC, hE⟩ := (minimal_iff ..).1 hm
    refine (accept_iff ..).2 ⟨t, ht, hS, ?_, hC, hE.symm⟩
    have hle : (leaves t).card ≤ G.taxa.card := by
      rw [hS]
      exact Finset.card_le_card (Finset.erase_subset ..)
    exact (height_lt_card t ht).le.trans hle
  · intro h
    obtain ⟨t, ht, hS, _, hc, he⟩ := (accept_iff ..).1 h
    exact ⟨t, ht, hS, (minimal_iff ..).2 ⟨hc, he.symm⟩⟩

end MinimalGraph
