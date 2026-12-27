module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

abbrev Side := Finset ℕ
abbrev Hierarchy := Finset Side
abbrev Split := Side × Side

def parts (s : Side) (h : Hierarchy) : Hierarchy :=
  h.filter fun a => a ⊂ s ∧ ¬ ∃ b ∈ h, a ⊂ b ∧ b ⊂ s

def partitions (s : Side) (c : Hierarchy) : Prop :=
  c.card ≥ 2 ∧ ∅ ∉ c ∧ c.biUnion id = s ∧
    ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint a b

/-- Includes the singleton leaves and the clade immediately opposite the anchor. -/
def topology (x : Side) (o : ℕ) (h : Hierarchy) : Prop :=
  o ∈ x ∧ x.erase o ∈ h ∧
  (∀ s ∈ h, s.Nonempty ∧ s ⊆ x.erase o) ∧
  (∀ t ∈ x.erase o, {t} ∈ h) ∧
  (∀ s ∈ h, ∀ u ∈ h, Disjoint s u ∨ s ⊆ u ∨ u ⊆ s) ∧
  (∀ s ∈ h, 1 < s.card → partitions s (parts s h))

def binary (h : Hierarchy) : Prop :=
  ∀ s ∈ h, 1 < s.card → (parts s h).card = 2

structure Source where
  taxa : Side
  anchor : ℕ
  tree : Hierarchy
  deriving DecidableEq

def sourceValid (g : Source) : Prop :=
  if g.taxa.card = 1 then g.anchor ∈ g.taxa ∧ g.tree = ∅
  else topology g.taxa g.anchor g.tree

def rules (g : Source) : Finset Split :=
  ((g.tree.filter fun a => 1 < a.card ∧ 1 < (g.taxa \ a).card).image
    (fun a => (a, g.taxa \ a)))

def realizes (h : Hierarchy) (r : Split) : Prop :=
  ∃ s ∈ h, s ∩ (r.1 ∪ r.2) = r.1 ∨ s ∩ (r.1 ∪ r.2) = r.2

def displays (h : Hierarchy) (g : Source) := ∀ r ∈ rules g, realizes h r

def projection (c : Hierarchy) (y : Side) : Hierarchy :=
  (c.image (· ∩ y)).erase ∅

def atVertex (x s : Side) (h : Hierarchy) : Hierarchy :=
  insert (x \ s) (parts s h)

def binaryRows (g : Source) : Finset Hierarchy :=
  insert {g.taxa} ((g.tree.image (fun a => ({a, g.taxa \ a} : Hierarchy))) ∪
    ((g.tree.filter (fun a => 1 < a.card)).image (fun a => atVertex g.taxa a g.tree)))

def quartets (g : Source) : Finset Split :=
  (rules g).biUnion fun r =>
    (r.1.powersetCard 2).product (r.2.powersetCard 2)

def singletons (s : Side) : Hierarchy := s.image (fun a => {a})

def quartetRows (a b : Side) : Finset Hierarchy :=
  let y := a ∪ b
  insert {y} (insert {a,b} (insert (insert a (singletons b))
    (insert (insert b (singletons a)) (y.image fun t => ({ {t}, y.erase t } : Hierarchy)))))

def allowed (gs : List Source) (c : Hierarchy) : Prop :=
  ∀ g ∈ gs, if binary g.tree then projection c g.taxa ∈ binaryRows g
  else ∀ r ∈ quartets g, projection c (r.1 ∪ r.2) ∈ quartetRows r.1 r.2

def validInput (x : Side) (gs : List Source) : Prop :=
  (∀ g ∈ gs, sourceValid g) ∧ gs.toFinset.biUnion Source.taxa = x

def parents (x : Side) (o : ℕ) (gs : List Source) (onlyBinary : Bool) : Finset Hierarchy :=
  x.powerset.powerset.filter fun h => topology x o h ∧
    (onlyBinary = true → binary h) ∧ ∀ g ∈ gs, displays h g

def arcs (x : Side) (gs : List Source) (onlyBinary : Bool) (s : Side) : Finset Hierarchy :=
  s.powerset.powerset.filter fun c => partitions s c ∧
    (onlyBinary = true → c.card = 2) ∧ allowed gs (insert (x \ s) c)

def inside (x : Side) (gs : List Source) (mode : Bool) : ℕ → Side → ℕ
  | 0, s => if s.card = 1 then 1 else 0
  | k+1, s => if s.card = 1 then 1 else
      ∑ c ∈ arcs x gs mode s, ∏ a ∈ c, inside x gs mode k a

def ways (x : Side) (gs : List Source) (mode : Bool) := inside x gs mode x.card

def outside (x : Side) (o : ℕ) (gs : List Source) (mode : Bool) : ℕ → Side → ℕ
  | 0, s => if s = x.erase o then 1 else 0
  | k+1, s => if s = x.erase o then 1 else
      ∑ v ∈ (x.erase o).powerset.filter (fun v => s ⊂ v),
        ∑ c ∈ (arcs x gs mode v).filter (fun c => s ∈ c),
          outside x o gs mode k v * ∏ b ∈ c.erase s, ways x gs mode b

def support (family : Finset Hierarchy) (s : Side) := (family.filter (s ∈ ·)).card

def parentsForRules (x : Side) (o : ℕ) (qs : Finset Split) (mode : Bool) :=
  x.powerset.powerset.filter fun h => topology x o h ∧
    (mode = true → binary h) ∧ ∀ q ∈ qs, realizes h q

def ruleInput (x : Side) (qs : Finset Split) : Prop :=
  ∀ q ∈ qs, q.1.card = 2 ∧ q.2.card = 2 ∧ Disjoint q.1 q.2 ∧ q.1 ∪ q.2 ⊆ x

def marker (x : Side) (z a b : ℕ) : Finset Split :=
  (x.erase z).image fun t => ({a,b}, {z,t})

def strictSystem (p : Finset Hierarchy) (h : Hierarchy) : Hierarchy :=
  h.filter fun s => support p s = p.card

def delannoy (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1,j+1 => delannoy c i (j+1) + delannoy c (i+1) j + c * delannoy c i j
termination_by i j => i+j

/-- Edge splits of an oriented caterpillar with endpoints u,v, anchored at u. -/
def spineSource (u v : ℕ) (leaves : List ℕ) : Source :=
  let x := insert u (insert v leaves.toFinset)
  let tails := (Finset.range (leaves.length+1)).image fun i => insert v (leaves.drop i).toFinset
  ⟨x, u, tails ∪ singletons (x.erase u)⟩

def spineInputs (u v : ℕ) (a b : List ℕ) := [spineSource u v a, spineSource u v b]
def spineTaxa (u v : ℕ) (a b : List ℕ) := insert u (insert v (a.toFinset ∪ b.toFinset))
def spineValid (u v : ℕ) (a b : List ℕ) := (u :: v :: (a ++ b)).Nodup
def spineTail (v : ℕ) (a b : List ℕ) (i j : ℕ) :=
  insert v ((a.drop i).toFinset ∪ (b.drop j).toFinset)
def diagonal (mode : Bool) : ℕ := if mode then 1 else 2

def trace {α : Type*} {k : Side} (y : Side) (f : k → α) : (k ∩ y : Side) → α :=
  fun t => f ⟨t.val, (Finset.mem_inter.mp t.property).1⟩

/-- Canonical colour names are in order of first occurrence. -/
def canonical {k : Side} (f : k → ℕ) : Prop :=
  ∀ t : k, ∀ j < f t, ∃ u : k, u.val < t.val ∧ f u = j

def permittedPrefix {m : ℕ} {k : Side} (ys : Fin m → Side) (rs : Fin m → Finset Hierarchy)
    (f : k → ℕ) : Prop :=
  ∀ i, ∃ c ∈ rs i, ∀ a b : (k ∩ ys i : Side),
    trace (ys i) f a = trace (ys i) f b ↔ ∃ part ∈ c, a.val ∈ part ∧ b.val ∈ part

def cover {m : ℕ} (k : Side) (ys : Fin m → Side) (w : Fin m → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ t ∈ k, 1 ≤ ∑ i : Fin m, if t ∈ ys i then w i else 0

end ParentCounts
-- END SHARED DEFINITIONS
