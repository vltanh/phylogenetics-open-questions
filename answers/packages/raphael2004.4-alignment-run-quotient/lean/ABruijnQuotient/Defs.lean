import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace ABruijnQuotient

structure Run where
  a : ℕ
  b : ℕ
  length : ℕ
  reverse : Bool

def Run.cutImage (r : Run) (p : ℕ) : ℕ :=
  r.b + if r.reverse then r.length - (p - r.a) else p - r.a

def Run.swap (r : Run) : Run := ⟨r.b, r.a, r.length, r.reverse⟩

def Run.HasEndpoints (r : Run) (cuts : Set ℕ) : Prop :=
  r.a ∈ cuts ∧ r.a + r.length ∈ cuts ∧
  r.b ∈ cuts ∧ r.b + r.length ∈ cuts

def Run.ClosedCuts (r : Run) (cuts : Set ℕ) : Prop :=
  (∀ p ∈ cuts, r.a ≤ p → p ≤ r.a + r.length → r.cutImage p ∈ cuts) ∧
  (∀ p ∈ cuts, r.b ≤ p → p ≤ r.b + r.length → r.swap.cutImage p ∈ cuts)

def IsTile (cuts : Set ℕ) (x y : ℕ) : Prop :=
  x < y ∧ x ∈ cuts ∧ y ∈ cuts ∧ ∀ p ∈ cuts, ¬ (x < p ∧ p < y)

def orient (length : ℕ) (reverse : Bool) (u : ℕ) : ℕ :=
  if reverse then length - 1 - u else u

inductive SignedWalk {d : ℕ} (edges : Fin d → Fin d → Bool → Prop) :
    Fin d → Fin d → Bool → Prop
  | refl (i) : SignedWalk edges i i false
  | cons {i j h : Fin d} {a b : Bool} :
      edges i j a → SignedWalk edges j h b → SignedWalk edges i h (a != b)

def SignedSystem {d : ℕ} (length : Fin d → ℕ)
    (edges : Fin d → Fin d → Bool → Prop) : Prop :=
  (∀ i, 0 < length i) ∧
  ∀ i j sign, edges i j sign → edges j i sign ∧ length i = length j

structure Frame (d : ℕ) where
  root : Fin d → Fin d
  flipped : Fin d → Bool
  twisted : Fin d → Bool

def Frame.Valid {d : ℕ} (f : Frame d)
    (edges : Fin d → Fin d → Bool → Prop) : Prop :=
  (∀ i, SignedWalk edges i (f.root i) (f.flipped i)) ∧
  (∀ i j sign, edges i j sign → f.root i = f.root j) ∧
  (∀ i, f.root (f.root i) = f.root i ∧ f.flipped (f.root i) = false ∧ f.root i ≤ i) ∧
  ∀ root, f.twisted root = true ↔
    ∃ i j sign, f.root i = root ∧ edges i j sign ∧ sign ≠ (f.flipped i != f.flipped j)

structure TilePoint {d : ℕ} (length : Fin d → ℕ) where
  tile : Fin d
  offset : ℕ
  bound : offset < length tile

def tileLabel {d : ℕ} {length : Fin d → ℕ} (f : Frame d)
    (p : TilePoint length) : Fin d × ℕ :=
  let root := f.root p.tile
  let length₀ := length p.tile
  let offset := orient length₀ (f.flipped p.tile) p.offset
  (root, if f.twisted root then min offset (orient length₀ true offset) else offset)

def tileRel {d : ℕ} {length : Fin d → ℕ}
    (edges : Fin d → Fin d → Bool → Prop) (p q : TilePoint length) : Prop :=
  ∃ sign, SignedWalk edges p.tile q.tile sign ∧
    q.offset = orient (length p.tile) sign p.offset

def foldedOffsets (length : ℕ) : Finset ℕ :=
  (Finset.range length).image (fun u => min u (orient length true u))

inductive SameComponent {α : Type} (edges : α → α → Prop) : α → α → Prop
  | refl (x) : SameComponent edges x x
  | edge {x y} : edges x y → SameComponent edges x y
  | symm {x y} : SameComponent edges x y → SameComponent edges y x
  | trans {x y z} : SameComponent edges x y → SameComponent edges y z →
      SameComponent edges x z

def shiftEdge {N : ℕ} (periods : Finset ℕ) (x y : Fin N) : Prop :=
  ∃ step ∈ periods, y.val = x.val + step

noncomputable def orbitLabel {N : ℕ} (edges : Fin N → Fin N → Prop) (x : Fin N) : ℕ := by
  classical
  let orbit := (Finset.univ : Finset (Fin N)).filter (SameComponent edges x)
  exact (orbit.image Fin.val).min' (by
    refine ⟨x.val, Finset.mem_image.mpr ?_⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩, rfl⟩)

noncomputable def orbitCount {N : ℕ} (edges : Fin N → Fin N → Prop) : ℕ :=
  ((Finset.univ : Finset (Fin N)).image (orbitLabel edges)).card

def joinPair {N : ℕ} (edges : Fin N → Fin N → Prop) (u v : Fin N)
    (x y : Fin N) : Prop :=
  edges x y ∨ (x = u ∧ y = v)

def collapsePrefix {N : ℕ} (edges : Fin N → Fin N → Prop) (p : ℕ)
    (x y : Fin N) : Prop :=
  edges x y ∨ (y.val = x.val + 1 ∧ y.val < p)

noncomputable def prefixRank {N : ℕ} (edges : Fin N → Fin N → Prop) (x : Fin N) (p : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin N)).filter
    (fun y => SameComponent edges x y ∧ y.val < p)).card

structure EdgeOccurrence (α : Type) where
  row : ℕ
  position : ℕ
  tail : Sum ℕ α
  head : Sum ℕ α
  length : ℕ

def EdgeOccurrence.relabel {α β : Type} (f : α → β)
    (edge : EdgeOccurrence α) : EdgeOccurrence β :=
  ⟨edge.row, edge.position, edge.tail.map id f, edge.head.map id f, edge.length⟩

def rawTileLabel {d : ℕ} {length : Fin d → ℕ} {N : ℕ}
    (start : Fin d → ℕ) (locate : Fin N ≃ TilePoint length)
    (frame : Frame d) (x : Fin N) : ℕ :=
  let tag := tileLabel frame (locate x)
  start tag.1 + tag.2

def pointWeight {N : ℕ} (x : Fin N) (p : ℕ) (y : Fin N) : ℕ × ℕ :=
  (if y = x then 1 else 0, if y.val < p then 1 else 0)

end ABruijnQuotient
-- END SHARED DEFINITIONS
