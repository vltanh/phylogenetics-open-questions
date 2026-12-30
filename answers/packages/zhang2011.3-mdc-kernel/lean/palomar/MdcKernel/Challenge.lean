module

public import Mathlib

@[expose] public section

/-! Literal rooted binary trees, extra-lineage scores and consensus factors. -/
namespace MdcKernelChallenge

-- BEGIN SHARED DEFINITIONS
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α
  deriving DecidableEq

variable {α : Type*} [DecidableEq α]

def leaves : Tree α → Finset α
  | .leaf a => {a}
  | .node l r => leaves l ∪ leaves r

def Valid : Tree α → Prop
  | .leaf _ => True
  | .node l r => Valid l ∧ Valid r ∧ Disjoint (leaves l) (leaves r)

/-- All vertex clades, including singleton clades and the root clade. -/
def clades : Tree α → Finset (Finset α)
  | .leaf a => {{a}}
  | .node l r => insert (leaves l ∪ leaves r) (clades l ∪ clades r)

/-- Number of maximal subtrees of `g` whose leaf sets lie in `a`. -/
def lineages : Tree α → Finset α → ℕ
  | .leaf x, a => if x ∈ a then 1 else 0
  | .node l r, a =>
      if leaves l ∪ leaves r ⊆ a then 1 else lineages l a + lineages r a

/-- Extra lineages on a species-tree cluster. -/
def extra (g : Tree α) (a : Finset α) : ℕ := lineages g a - 1

/-- For single-copy inputs on the same labels the singleton and root terms vanish. -/
def dc (g s : Tree α) : ℕ := ∑ a ∈ clades s, extra g a

def total {ι : Type*} [Fintype ι] (g : ι → Tree α) (s : Tree α) : ℕ :=
  ∑ i, dc (g i) s

/-- The all-clade strict consensus. The index `i₀` supplies a finite carrier. -/
def common {ι : Type*} [Fintype ι] (g : ι → Tree α) (i₀ : ι) :
    Finset (Finset α) :=
  (clades (g i₀)).filter (fun a => ∀ i, a ∈ clades (g i))

def deficit {ι : Type*} [Fintype ι] (g : ι → Tree α) (i₀ : ι) : ℕ :=
  (clades (g i₀)).card - (common g i₀).card

/-- A common binary skeleton is a rooted binary tree over block identifiers.
Replacing each skeleton leaf by a block tree regrafts disjoint factors. -/
def subst {β : Type*} (t : Tree β) (f : β → Tree α) : Tree α :=
  match t with
  | .leaf b => f b
  | .node l r => .node (subst l f) (subst r f)

/-- A finite optimization problem over local resolutions. Scores below are
literal extra-lineage scores. The candidate sets are explicitly supplied. -/
def LocalMinimum {ι : Type*} [Fintype ι] (g : ι → Tree α)
    (candidates : Finset (Tree α)) (s : Tree α) : Prop :=
  s ∈ candidates ∧ ∀ t ∈ candidates, total g s ≤ total g t
-- END SHARED DEFINITIONS

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α : Type*} [DecidableEq α]

 theorem leaves_nonempty (t : Tree α) : (leaves t).Nonempty := by
  sorry

 theorem clade_subset (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a ⊆ leaves t := by
  sorry

 theorem clade_nonempty (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a.Nonempty := by
  sorry

 theorem root_mem_clades (t : Tree α) : leaves t ∈ clades t := by
  sorry

 theorem disjoint_clades {l r : Tree α} (h : Disjoint (leaves l) (leaves r)) :
    Disjoint (clades l) (clades r) := by
  sorry

 theorem root_not_child_clades {l r : Tree α}
    (h : Disjoint (leaves l) (leaves r)) :
    leaves l ∪ leaves r ∉ clades l ∪ clades r := by
  sorry

 theorem clades_card (t : Tree α) (ht : Valid t) :
    (clades t).card + 1 = 2 * (leaves t).card := by
  sorry

 theorem lineages_of_subset (t : Tree α) (a : Finset α)
    (h : leaves t ⊆ a) : lineages t a = 1 := by
  sorry

 theorem lineages_zero_iff (t : Tree α) (a : Finset α) :
    lineages t a = 0 ↔ Disjoint (leaves t) a := by
  sorry

 theorem lineages_pos {t : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves t) : 1 ≤ lineages t a := by
  sorry

 theorem lineages_one_clade (t : Tree α) (a : Finset α)
    (h : lineages t a = 1) : a ∩ leaves t ∈ clades t := by
  sorry

 theorem missing_clade_cost {g : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves g) (hm : a ∉ clades g) :
    1 ≤ extra g a := by
  sorry

 theorem missing_clades_le_dc (g s : Tree α) (h : leaves s = leaves g) :
    (clades s \ clades g).card ≤ dc g s := by
  sorry

 theorem lineages_clade (g : Tree α) (hg : Valid g)
    {a : Finset α} (ha : a ∈ clades g) : lineages g a = 1 := by
  sorry

 theorem dc_self (g : Tree α) (hg : Valid g) : dc g g = 0 := by
  sorry

 theorem dc_zero_iff_clades (g s : Tree α) (hg : Valid g)
    (hs : Valid s) (h : leaves s = leaves g) :
    dc g s = 0 ↔ clades s = clades g := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem mem_common (g : ι → Tree α) (i₀ : ι) (a : Finset α) :
    a ∈ common g i₀ ↔ ∀ i, a ∈ clades (g i) := by
  sorry

 theorem consensus_cover (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    clades s ⊆ common g i₀ ∪ Finset.univ.biUnion
      (fun i => clades s \ clades (g i)) := by
  sorry

 theorem consensus_card_bound (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    (clades s).card ≤ (common g i₀).card +
      ∑ i, (clades s \ clades (g i)).card := by
  sorry

 theorem deficit_le_total (g : ι → Tree α) (i₀ : ι) (s : Tree α)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s) :
    deficit g i₀ ≤ total g s := by
  sorry

 theorem total_congr_clades (g : ι → Tree α) {s t : Tree α}
    (h : clades s = clades t) : total g s = total g t := by
  sorry

 theorem many_genes_input (g : ι → Tree α) (s : Tree α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hm : k < Fintype.card ι) (hbudget : total g s ≤ k) :
    ∃ i, clades s = clades (g i) ∧ total g (g i) = total g s := by
  sorry

 theorem input_scan_iff (g : ι → Tree α) (u : Finset α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hleaves : ∀ i, leaves (g i) = u)
    (hm : k < Fintype.card ι) :
    (∃ s, Valid s ∧ leaves s = u ∧ total g s ≤ k) ↔
      ∃ i, total g (g i) ≤ k := by
  sorry

 theorem factor_count_le_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    Fintype.card J ≤ ∑ j, (d j - 2) := by
  sorry

 theorem reduced_taxa_le_three_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    (∑ j, d j) ≤ 3 * ∑ j, (d j - 2) := by
  sorry

 theorem maximum_factor_size {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (j : J) :
    d j ≤ (∑ a, (d a - 2)) + 2 := by
  sorry

 theorem kernel_size_bounds {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (m k : ℕ)
    (hq : (∑ j, (d j - 2)) ≤ k) (hm : m ≤ k) :
    (∑ j, d j) ≤ 3 * k ∧ m * (∑ j, d j) ≤ 3 * k * k := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge

/-- Finite rooted multifurcating tree shapes. Arity is part of the constructor.
`Full` rules out empty or unary internal nodes. -/
inductive Shape where
  | tip : Shape
  | fork (d : ℕ) (child : Fin d → Shape) : Shape

namespace Shape

def leafCount : Shape → ℕ
  | .tip => 1
  | .fork _ f => ∑ i, leafCount (f i)

def internalCount : Shape → ℕ
  | .tip => 0
  | .fork _ f => 1 + ∑ i, internalCount (f i)

def refinementDeficit : Shape → ℕ
  | .tip => 0
  | .fork d f => (d - 2) + ∑ i, refinementDeficit (f i)

def factorTaxa : Shape → ℕ
  | .tip => 0
  | .fork d f => (if 3 ≤ d then d else 0) + ∑ i, factorTaxa (f i)

def factorCount : Shape → ℕ
  | .tip => 0
  | .fork d f => (if 3 ≤ d then 1 else 0) + ∑ i, factorCount (f i)

def Full : Shape → Prop
  | .tip => True
  | .fork d f => 2 ≤ d ∧ ∀ i, Full (f i)

 theorem count_identity (t : Shape) (ht : Full t) :
    leafCount t = internalCount t + 1 + refinementDeficit t := by
  sorry

 theorem cluster_deficit_identity (t : Shape) (ht : Full t) :
    (2 * leafCount t - 1) - (leafCount t + internalCount t) =
      refinementDeficit t := by
  sorry

 theorem factor_taxa_bound (t : Shape) :
    factorTaxa t ≤ 3 * refinementDeficit t := by
  sorry

 theorem factor_count_bound (t : Shape) :
    factorCount t ≤ refinementDeficit t := by
  sorry

end Shape

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The incidence counts of an actual strict consensus shape. The old
Pareto/decomposition theorem is not hidden in this correspondence. -/
def ConsensusShape (g : ι → Tree α) (i₀ : ι) (h : Shape) : Prop :=
  Shape.Full h ∧ Shape.leafCount h = (leaves (g i₀)).card ∧
    Shape.leafCount h + Shape.internalCount h = (common g i₀).card

 theorem consensus_shape_deficit (g : ι → Tree α) (i₀ : ι) (h : Shape)
    (hg : Valid (g i₀)) (hh : ConsensusShape g i₀ h) :
    Shape.refinementDeficit h = deficit g i₀ := by
  sorry

 theorem consensus_kernel_size (g : ι → Tree α) (i₀ : ι) (h : Shape)
    (s : Tree α) (k : ℕ) (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hh : ConsensusShape g i₀ h) (hb : total g s ≤ k) :
    Shape.factorTaxa h ≤ 3 * k ∧ Shape.factorCount h ≤ k := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem lineages_node_left {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves g) :
    lineages (.node g h) a = lineages g a := by
  sorry

 theorem lineages_node_right {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves h) :
    lineages (.node g h) a = lineages h a := by
  sorry

 theorem dc_species_node (g l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    dc g (.node l r) = extra g (leaves l ∪ leaves r) + dc g l + dc g r := by
  sorry

/-- Literal extra-lineage scores add under a shared binary join. Repeated
application proves score preservation for the kernel's common caterpillar. -/
 theorem dc_graft (g h s t : Tree α)
    (hd : Disjoint (leaves g) (leaves h))
    (hs : leaves s = leaves g) (ht : leaves t = leaves h) :
    dc (.node g h) (.node s t) = dc g s + dc h t := by
  sorry

 theorem total_graft (g h : ι → Tree α) (s t : Tree α)
    (hd : ∀ i, Disjoint (leaves (g i)) (leaves (h i)))
    (hs : ∀ i, leaves s = leaves (g i))
    (ht : ∀ i, leaves t = leaves (h i)) :
    total (fun i => .node (g i) (h i)) (.node s t) = total g s + total h t := by
  sorry

/-- Exact optimization over an explicit product of local resolutions. -/
 theorem product_optimum {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j)) (best : ∀ j, β j)
    (hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ t ∈ allowed j, cost j (best j) ≤ cost j t) :
    (∀ j, best j ∈ allowed j) ∧
      ∀ t : (∀ j, β j), (∀ j, t j ∈ allowed j) →
        (∑ j, cost j (best j)) ≤ ∑ j, cost j (t j) := by
  sorry

 theorem product_optimal_iff {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j))
    (best t : ∀ j, β j) (_hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ u ∈ allowed j, cost j (best j) ≤ cost j u)
    (ht : ∀ j, t j ∈ allowed j) :
    (∑ j, cost j (t j)) = (∑ j, cost j (best j)) ↔
      ∀ j, cost j (t j) = cost j (best j) := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Cluster weight table underlying exact subset dynamic programming. -/
def weight (g : ι → Tree α) (a : Finset α) : ℕ := ∑ i, extra (g i) a

def treeWeight (w : Finset α → ℕ) (s : Tree α) : ℕ := ∑ a ∈ clades s, w a

 theorem total_eq_treeWeight (g : ι → Tree α) (s : Tree α) :
    total g s = treeWeight (weight g) s := by
  sorry

 theorem treeWeight_node (w : Finset α → ℕ) (l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    treeWeight w (.node l r) =
      w (leaves l ∪ leaves r) + treeWeight w l + treeWeight w r := by
  sorry

/-- A lower certificate for every tree on a subset of `u`. The displayed
inequalities are exactly the singleton and split checks in a subset DP. -/
def Bellman (u : Finset α) (w p : Finset α → ℕ) : Prop :=
  (∀ x ∈ u, p {x} ≤ w {x}) ∧
  ∀ a b : Finset α, a.Nonempty → b.Nonempty → Disjoint a b →
    a ∪ b ⊆ u → p (a ∪ b) ≤ w (a ∪ b) + p a + p b

 theorem bellman_lower_bound (u : Finset α) (w p : Finset α → ℕ)
    (hp : Bellman u w p) (s : Tree α) (hs : Valid s) (hu : leaves s ⊆ u) :
    p (leaves s) ≤ treeWeight w s := by
  sorry

/-- A potential table and a literal tree attaining its root value certify an
exact local MDC optimum, not merely the consistency of an abstract score table. -/
 theorem bellman_mdc_certificate (u : Finset α) (g : ι → Tree α)
    (p : Finset α → ℕ) (hp : Bellman u (weight g) p)
    (s : Tree α) (_hs : Valid s) (_hleaves : leaves s = u)
    (hattain : total g s = p u) :
    ∀ t, Valid t → leaves t = u → total g s ≤ total g t := by
  sorry

/-- The number of ordered disjoint assignments of elements of a d-set to
left child, right child, or neither is exactly 3^d. -/
 theorem split_assignment_count (d : ℕ) :
    Fintype.card (Fin d → Fin 3) = 3 ^ d := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge

/-- Three literal labelled triplets, used only to document the published
minimum-rooted-triplet-inconsistency boundary for incomplete inputs. -/
def triplet0 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
def triplet1 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)
def triplet2 : Tree (Fin 3) := .node (.node (.leaf 1) (.leaf 2)) (.leaf 0)

 theorem triplet_dc_table :
    (dc triplet0 triplet0, dc triplet0 triplet1, dc triplet0 triplet2) =
      (0, 1, 1) := by
  sorry

end MdcKernelChallenge


namespace MdcKernelChallenge

variable {α : Type*} [DecidableEq α]

/-- Restriction with unary vertices suppressed. Only nonempty restrictions are scored. -/
def restrictTo (u : Finset α) : Tree α → Tree α
  | .leaf x => .leaf x
  | .node l r =>
      if leaves l ∩ u = ∅ then restrictTo u r
      else if leaves r ∩ u = ∅ then restrictTo u l
      else .node (restrictTo u l) (restrictTo u r)

 theorem restriction_spec (u : Finset α) (s : Tree α) (hs : Valid s)
    (hn : leaves s ∩ u ≠ ∅) :
    Valid (restrictTo u s) ∧ leaves (restrictTo u s) = leaves s ∩ u ∧
    ∀ a ∈ clades s, a ∩ u ≠ ∅ → a ∩ u ∈ clades (restrictTo u s) := by
  sorry

 theorem clade_laminar (s : Tree α) (hs : Valid s) {a b : Finset α}
    (ha : a ∈ clades s) (hb : b ∈ clades s) : a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
  sorry

def mixedBelow (g : Tree α) (a v : Finset α) : Finset (Finset α) :=
  (clades g).filter fun b => b ⊂ v ∧ ¬ Disjoint a b ∧ ¬ b ⊆ a

 theorem mixed_budget (g t : Tree α) (hg : Valid g) (ht : Valid t)
    (he : leaves t = leaves g) (a : Finset α) (ha : a ∈ clades t) :
    ∃ v ∈ clades g, a ⊆ v ∧ (mixedBelow g a v).card ≤ dc g t := by
  sorry

 theorem anchor_frontier (g s : Tree α) (hg : Valid g) (hs : Valid s)
    (hc : leaves g ⊆ leaves s) (a : Finset α) (ha : a ∈ clades s)
    (hn : a ∩ leaves g ≠ ∅) :
    ∃ v ∈ clades g, a ∩ leaves g ⊆ v ∧
      (mixedBelow g (a ∩ leaves g) v).card ≤ dc g (restrictTo (leaves g) s) := by
  sorry

 theorem anchor_average {ι : Type*} (f : ι → ℕ) (w : Finset ι)
    (hn : w.Nonempty) (k : ℕ) (h : ∑ i ∈ w, f i ≤ k) :
    ∃ i ∈ w, f i ≤ k / w.card := by
  sorry

def inducedCost (g t : Tree α) : ℕ :=
  if leaves t ∩ leaves g = ∅ then 0 else dc g (restrictTo (leaves g) t)

 theorem induced_join (g l r : Tree α) (hs : Valid (.node l r)) :
    inducedCost g (.node l r) = inducedCost g l + inducedCost g r +
      if leaves l ∩ leaves g = ∅ ∨ leaves r ∩ leaves g = ∅ then 0
      else extra g ((leaves l ∪ leaves r) ∩ leaves g) := by
  sorry

end MdcKernelChallenge

namespace MdcKernelChallenge

variable {α : Type*} [DecidableEq α]

/-- Cost on the terminal edges of the observed species tree. -/
def terminalCost (g : Tree α) : ℕ :=
  ∑ x ∈ leaves g, extra g {x}

theorem singleton_clade (s : Tree α) (x : α) (hx : x ∈ leaves s) :
    {x} ∈ clades s := by
  sorry

theorem representative_exists (g : Tree α) (u : Finset α) (hu : u.Nonempty)
    (sub : u ⊆ leaves g) :
    ∃ t : Tree α, Valid t ∧ leaves t = u ∧ ∀ a, lineages t a ≤ lineages g a := by
  sorry

theorem representative_cost (g t s : Tree α) (ht : Valid t)
    (he : leaves t = leaves g) (hd : ∀ a, lineages t a ≤ lineages g a)
    (hs : leaves s = leaves g) :
    dc t s + terminalCost g ≤ dc g s := by
  sorry

theorem multicopy_frontier (g : Tree α) :
    ∃ t : Tree α, Valid t ∧ leaves t = leaves g ∧
      ∀ s, Valid s → leaves g ⊆ leaves s →
        ∀ a ∈ clades s, a ∩ leaves g ≠ ∅ →
        ∃ v ∈ clades t, a ∩ leaves g ⊆ v ∧
          (mixedBelow t (a ∩ leaves g) v).card + terminalCost g ≤ inducedCost g s := by
  sorry

theorem induced_leaf (g : Tree α) (x : α) :
    inducedCost g (.leaf x) = if x ∈ leaves g then extra g {x} else 0 := by
  sorry

/-- The representatives are fixed before the candidate species tree is chosen.
The same low-cost anchor witnesses every projected clade of that candidate. -/
theorem profile_frontiers {ι : Type*} [Fintype ι] (g : ι → Tree α)
    (w : Finset ι) (hw : w.Nonempty) :
    ∃ t : ι → Tree α, (∀ i, Valid (t i) ∧ leaves (t i) = leaves (g i)) ∧
      ∀ (s : Tree α), Valid s → (∀ i, leaves (g i) ⊆ leaves s) →
      ∀ k : ℕ, ∑ i, inducedCost (g i) s ≤ k →
      (∑ i, terminalCost (g i)) ≤ k ∧
      ∃ i ∈ w, ∀ a ∈ clades s, a ∩ leaves (g i) ≠ ∅ →
        ∃ v ∈ clades (t i), a ∩ leaves (g i) ⊆ v ∧
          (mixedBelow (t i) (a ∩ leaves (g i)) v).card ≤
            (k - ∑ j, terminalCost (g j)) / w.card := by
  sorry

theorem factor_power_sum {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ s, 1 ≤ q i) (b : ℕ) (hb : 2 ≤ b) :
    ∑ i ∈ s, b ^ q i ≤ b ^ ∑ i ∈ s, q i := by
  sorry

end MdcKernelChallenge
