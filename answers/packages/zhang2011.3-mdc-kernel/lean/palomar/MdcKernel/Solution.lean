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
  induction t with
  | leaf a => exact ⟨a, by simp [leaves]⟩
  | node l r ihl ihr => exact ihl.mono Finset.subset_union_left

 theorem clade_subset (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a ⊆ leaves t := by
  induction t with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; exact Finset.Subset.refl _
  | node l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with h | h | h
      · exact h ▸ Finset.Subset.refl _
      · exact (ihl h).trans Finset.subset_union_left
      · exact (ihr h).trans Finset.subset_union_right

 theorem clade_nonempty (t : Tree α) {a : Finset α} (ha : a ∈ clades t) :
    a.Nonempty := by
  induction t with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; exact ⟨x, by simp⟩
  | node l r ihl ihr =>
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with h | h | h
      · subst a; exact (leaves_nonempty l).mono Finset.subset_union_left
      · exact ihl h
      · exact ihr h

 theorem root_mem_clades (t : Tree α) : leaves t ∈ clades t := by
  cases t <;> simp [leaves, clades]

 theorem disjoint_clades {l r : Tree α} (h : Disjoint (leaves l) (leaves r)) :
    Disjoint (clades l) (clades r) := by
  apply Finset.disjoint_left.mpr
  intro a hal har
  obtain ⟨x, hx⟩ := clade_nonempty l hal
  exact Finset.disjoint_left.mp h (clade_subset l hal hx) (clade_subset r har hx)

 theorem root_not_child_clades {l r : Tree α}
    (h : Disjoint (leaves l) (leaves r)) :
    leaves l ∪ leaves r ∉ clades l ∪ clades r := by
  intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨x, hx⟩ := leaves_nonempty r
    exact Finset.disjoint_left.mp h
      (clade_subset l ha (Finset.mem_union_right _ hx)) hx
  · obtain ⟨x, hx⟩ := leaves_nonempty l
    exact Finset.disjoint_left.mp h hx
      (clade_subset r ha (Finset.mem_union_left _ hx))

 theorem clades_card (t : Tree α) (ht : Valid t) :
    (clades t).card + 1 = 2 * (leaves t).card := by
  induction t with
  | leaf a => simp [clades, leaves]
  | node l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := ht
      have hcl := ihl hl
      have hcr := ihr hr
      rw [clades, Finset.card_insert_of_notMem (root_not_child_clades hd),
        Finset.card_union_of_disjoint (disjoint_clades hd), leaves,
        Finset.card_union_of_disjoint hd]
      omega

 theorem lineages_of_subset (t : Tree α) (a : Finset α)
    (h : leaves t ⊆ a) : lineages t a = 1 := by
  cases t with
  | leaf x =>
      have hx : x ∈ a := by simpa [leaves] using h
      simp [lineages, hx]
  | node l r =>
      change leaves l ∪ leaves r ⊆ a at h
      simp [lineages, h]

 theorem lineages_zero_iff (t : Tree α) (a : Finset α) :
    lineages t a = 0 ↔ Disjoint (leaves t) a := by
  induction t with
  | leaf x => simp [lineages, leaves]
  | node l r ihl ihr =>
      by_cases h : leaves l ∪ leaves r ⊆ a
      · have hn : ¬ Disjoint (leaves l ∪ leaves r) a := by
          obtain ⟨x, hx⟩ := (leaves_nonempty l).mono Finset.subset_union_left
          intro hd
          exact Finset.disjoint_left.mp hd hx (h hx)
        simp [lineages, leaves, h, hn]
      · simp [lineages, leaves, h, ihl, ihr]

 theorem lineages_pos {t : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves t) : 1 ≤ lineages t a := by
  have hn : lineages t a ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := ha
    exact Finset.disjoint_left.mp ((lineages_zero_iff t a).mp hz) (hs hx) hx
  omega

 theorem lineages_one_clade (t : Tree α) (a : Finset α)
    (h : lineages t a = 1) : a ∩ leaves t ∈ clades t := by
  induction t with
  | leaf x =>
      have hx : x ∈ a := by simpa [lineages] using h
      simp [leaves, clades, hx]
  | node l r ihl ihr =>
      by_cases hs : leaves l ∪ leaves r ⊆ a
      · have he : a ∩ (leaves l ∪ leaves r) = leaves l ∪ leaves r :=
          Finset.inter_eq_right.mpr hs
        simp [leaves, clades, he]
      · have hadd : lineages l a + lineages r a = 1 := by
          simpa [lineages, hs] using h
        have hcases : (lineages l a = 1 ∧ lineages r a = 0) ∨
            (lineages l a = 0 ∧ lineages r a = 1) := by omega
        rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hz : a ∩ leaves r = ∅ := by
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (((lineages_zero_iff r a).mp hr).symm)
          have hm := ihl hl
          simpa [leaves, clades, Finset.inter_union_distrib_left, hz] using
            (Finset.mem_insert_of_mem
              (Finset.mem_union_left (clades r) hm))
        · have hz : a ∩ leaves l = ∅ := by
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (((lineages_zero_iff l a).mp hl).symm)
          have hm := ihr hr
          simpa [leaves, clades, Finset.inter_union_distrib_left, hz] using
            (Finset.mem_insert_of_mem
              (Finset.mem_union_right (clades l) hm))

 theorem missing_clade_cost {g : Tree α} {a : Finset α}
    (ha : a.Nonempty) (hs : a ⊆ leaves g) (hm : a ∉ clades g) :
    1 ≤ extra g a := by
  have hp := lineages_pos ha hs
  have hn : lineages g a ≠ 1 := by
    intro h
    have hc := lineages_one_clade g a h
    rw [Finset.inter_eq_left.mpr hs] at hc
    exact hm hc
  unfold extra
  omega

 theorem missing_clades_le_dc (g s : Tree α) (h : leaves s = leaves g) :
    (clades s \ clades g).card ≤ dc g s := by
  classical
  have hsum : (clades s \ clades g).card ≤
      ∑ a ∈ clades s \ clades g, extra g a := by
    calc
      (clades s \ clades g).card = ∑ _a ∈ clades s \ clades g, 1 := by simp
      _ ≤ ∑ a ∈ clades s \ clades g, extra g a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨has, hag⟩ := Finset.mem_sdiff.mp ha
        exact missing_clade_cost (clade_nonempty s has)
          (h ▸ clade_subset s has) hag
  unfold dc
  exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _))

 theorem lineages_clade (g : Tree α) (hg : Valid g)
    {a : Finset α} (ha : a ∈ clades g) : lineages g a = 1 := by
  induction g with
  | leaf x =>
      have he : a = {x} := by simpa [clades] using ha
      subst a; simp [lineages]
  | node l r ihl ihr =>
      obtain ⟨hvl, hvr, hd⟩ := hg
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with hroot | hl | hr
      · subst a; simp [lineages]
      · have hzero : lineages r a = 0 := by
          apply (lineages_zero_iff r a).mpr
          apply Finset.disjoint_left.mpr
          intro x hxr hxa
          exact Finset.disjoint_left.mp hd (clade_subset l hl hxa) hxr
        by_cases hwhole : leaves l ∪ leaves r ⊆ a
        · simp [lineages, hwhole]
        · simp [lineages, hwhole, ihl hvl hl, hzero]
      · have hzero : lineages l a = 0 := by
          apply (lineages_zero_iff l a).mpr
          apply Finset.disjoint_left.mpr
          intro x hxl hxa
          exact Finset.disjoint_left.mp hd hxl (clade_subset r hr hxa)
        by_cases hwhole : leaves l ∪ leaves r ⊆ a
        · simp [lineages, hwhole]
        · simp [lineages, hwhole, ihr hvr hr, hzero]

 theorem dc_self (g : Tree α) (hg : Valid g) : dc g g = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  simp [extra, lineages_clade g hg ha]

 theorem dc_zero_iff_clades (g s : Tree α) (hg : Valid g)
    (hs : Valid s) (h : leaves s = leaves g) :
    dc g s = 0 ↔ clades s = clades g := by
  constructor
  · intro hz
    have hmiss := missing_clades_le_dc g s h
    rw [hz] at hmiss
    have hempty : clades s \ clades g = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : clades s ⊆ clades g := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hcard : (clades s).card = (clades g).card := by
      have a := clades_card s hs
      have b := clades_card g hg
      rw [h] at a
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro hc
    unfold dc
    rw [hc]
    exact dc_self g hg

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem mem_common (g : ι → Tree α) (i₀ : ι) (a : Finset α) :
    a ∈ common g i₀ ↔ ∀ i, a ∈ clades (g i) := by
  classical
  simp only [common, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h i₀, h⟩⟩

 theorem consensus_cover (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    clades s ⊆ common g i₀ ∪ Finset.univ.biUnion
      (fun i => clades s \ clades (g i)) := by
  classical
  intro a ha
  by_cases hc : a ∈ common g i₀
  · exact Finset.mem_union_left _ hc
  · have hex : ∃ i, a ∉ clades (g i) := by
      by_contra h
      push Not at h
      exact hc ((mem_common g i₀ a).mpr h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨ha, hi⟩⟩)

 theorem consensus_card_bound (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    (clades s).card ≤ (common g i₀).card +
      ∑ i, (clades s \ clades (g i)).card := by
  classical
  calc
    (clades s).card ≤ (common g i₀ ∪ Finset.univ.biUnion
        (fun i => clades s \ clades (g i))).card :=
      Finset.card_le_card (consensus_cover g i₀ s)
    _ ≤ (common g i₀).card +
        (Finset.univ.biUnion (fun i => clades s \ clades (g i))).card :=
      Finset.card_union_le _ _
    _ ≤ (common g i₀).card + ∑ i, (clades s \ clades (g i)).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

 theorem deficit_le_total (g : ι → Tree α) (i₀ : ι) (s : Tree α)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s) :
    deficit g i₀ ≤ total g s := by
  have hc : (clades s).card = (clades (g i₀)).card := by
    have a := clades_card s hs
    have b := clades_card (g i₀) (hg i₀)
    rw [hleaves i₀] at b
    omega
  have hb := consensus_card_bound g i₀ s
  have hm : (∑ i, (clades s \ clades (g i)).card) ≤ total g s := by
    apply Finset.sum_le_sum
    intro i _
    exact missing_clades_le_dc (g i) s (hleaves i).symm
  unfold deficit
  omega

 theorem total_congr_clades (g : ι → Tree α) {s t : Tree α}
    (h : clades s = clades t) : total g s = total g t := by
  unfold total dc
  simp only [h]

 theorem many_genes_input (g : ι → Tree α) (s : Tree α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hm : k < Fintype.card ι) (hbudget : total g s ≤ k) :
    ∃ i, clades s = clades (g i) ∧ total g (g i) = total g s := by
  classical
  have hex : ∃ i, dc (g i) s = 0 := by
    by_contra h
    push Not at h
    have hb : Fintype.card ι ≤ total g s := by
      calc
        Fintype.card ι = ∑ _i : ι, 1 := by simp
        _ ≤ total g s := by
          apply Finset.sum_le_sum
          intro i _
          have hi := h i
          omega
    omega
  obtain ⟨i, hi⟩ := hex
  have hc : clades s = clades (g i) :=
    (dc_zero_iff_clades (g i) s (hg i) hs (hleaves i).symm).mp hi
  exact ⟨i, hc, (total_congr_clades g hc).symm⟩

 theorem input_scan_iff (g : ι → Tree α) (u : Finset α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hleaves : ∀ i, leaves (g i) = u)
    (hm : k < Fintype.card ι) :
    (∃ s, Valid s ∧ leaves s = u ∧ total g s ≤ k) ↔
      ∃ i, total g (g i) ≤ k := by
  constructor
  · rintro ⟨s, hs, hlu, hb⟩
    obtain ⟨i, _, hi⟩ := many_genes_input g s k hg hs
      (fun i => (hleaves i).trans hlu.symm) hm hb
    exact ⟨i, hi ▸ hb⟩
  · rintro ⟨i, hi⟩
    exact ⟨g i, hg i, hleaves i, hi⟩

 theorem factor_count_le_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    Fintype.card J ≤ ∑ j, (d j - 2) := by
  calc
    Fintype.card J = ∑ _j : J, 1 := by simp
    _ ≤ ∑ j, (d j - 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hd j
      omega

 theorem reduced_taxa_le_three_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    (∑ j, d j) ≤ 3 * ∑ j, (d j - 2) := by
  calc
    (∑ j, d j) ≤ ∑ j, 3 * (d j - 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hd j
      omega
    _ = 3 * ∑ j, (d j - 2) := by rw [Finset.mul_sum]

 theorem maximum_factor_size {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (j : J) :
    d j ≤ (∑ a, (d a - 2)) + 2 := by
  have hsum : d j - 2 ≤ ∑ a, (d a - 2) :=
    Finset.single_le_sum (f := fun i => d i - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := hd j
  omega

 theorem kernel_size_bounds {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (m k : ℕ)
    (hq : (∑ j, (d j - 2)) ≤ k) (hm : m ≤ k) :
    (∑ j, d j) ≤ 3 * k ∧ m * (∑ j, d j) ≤ 3 * k * k := by
  have hn := (reduced_taxa_le_three_deficit d hd).trans
    (Nat.mul_le_mul_left 3 hq)
  constructor
  · exact hn
  · calc
      m * (∑ j, d j) ≤ k * (3 * k) := Nat.mul_le_mul hm hn
      _ = 3 * k * k := by ring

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
  induction t with
  | tip => simp [leafCount, internalCount, refinementDeficit]
  | fork d f ih =>
      obtain ⟨hd, hf⟩ := ht
      have he : (∑ i, leafCount (f i)) =
          (∑ i, internalCount (f i)) + d + (∑ i, refinementDeficit (f i)) := by
        calc
          (∑ i, leafCount (f i)) =
              ∑ i, (internalCount (f i) + 1 + refinementDeficit (f i)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact ih i (hf i)
          _ = _ := by simp [Finset.sum_add_distrib]
      simp only [leafCount, internalCount, refinementDeficit]
      omega

 theorem cluster_deficit_identity (t : Shape) (ht : Full t) :
    (2 * leafCount t - 1) - (leafCount t + internalCount t) =
      refinementDeficit t := by
  have he := count_identity t ht
  omega

 theorem factor_taxa_bound (t : Shape) :
    factorTaxa t ≤ 3 * refinementDeficit t := by
  induction t with
  | tip => simp [factorTaxa, refinementDeficit]
  | fork d f ih =>
      have he : (if 3 ≤ d then d else 0) ≤ 3 * (d - 2) := by
        split_ifs <;> omega
      have hs : (∑ i, factorTaxa (f i)) ≤ 3 * ∑ i, refinementDeficit (f i) := by
        calc
          (∑ i, factorTaxa (f i)) ≤ ∑ i, 3 * refinementDeficit (f i) := by
            exact Finset.sum_le_sum (fun i _ => ih i)
          _ = _ := by rw [Finset.mul_sum]
      simp only [factorTaxa, refinementDeficit]
      omega

 theorem factor_count_bound (t : Shape) :
    factorCount t ≤ refinementDeficit t := by
  induction t with
  | tip => simp [factorCount, refinementDeficit]
  | fork d f ih =>
      have he : (if 3 ≤ d then 1 else 0) ≤ d - 2 := by
        split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin d) _ => ih i)
      simp only [factorCount, refinementDeficit]
      omega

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
  obtain ⟨hfull, hleaf, hnode⟩ := hh
  have ht := clades_card (g i₀) hg
  have he := Shape.cluster_deficit_identity h hfull
  unfold deficit
  omega

 theorem consensus_kernel_size (g : ι → Tree α) (i₀ : ι) (h : Shape)
    (s : Tree α) (k : ℕ) (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hh : ConsensusShape g i₀ h) (hb : total g s ≤ k) :
    Shape.factorTaxa h ≤ 3 * k ∧ Shape.factorCount h ≤ k := by
  have hd := (deficit_le_total g i₀ s hg hs hleaves).trans hb
  have he := consensus_shape_deficit g i₀ h (hg i₀) hh
  have ht := Shape.factor_taxa_bound h
  have hc := Shape.factor_count_bound h
  omega

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem lineages_node_left {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves g) :
    lineages (.node g h) a = lineages g a := by
  have hz : lineages h a = 0 := by
    apply (lineages_zero_iff h a).mpr
    apply Finset.disjoint_left.mpr
    intro x hxh hxa
    exact Finset.disjoint_left.mp hd (ha hxa) hxh
  have hn : ¬ leaves g ∪ leaves h ⊆ a := by
    intro hs
    obtain ⟨x, hx⟩ := leaves_nonempty h
    exact Finset.disjoint_left.mp hd (ha (hs (Finset.mem_union_right _ hx))) hx
  simp [lineages, hn, hz]

 theorem lineages_node_right {g h : Tree α} {a : Finset α}
    (hd : Disjoint (leaves g) (leaves h)) (ha : a ⊆ leaves h) :
    lineages (.node g h) a = lineages h a := by
  have hz : lineages g a = 0 := by
    apply (lineages_zero_iff g a).mpr
    apply Finset.disjoint_left.mpr
    intro x hxg hxa
    exact Finset.disjoint_left.mp hd hxg (ha hxa)
  have hn : ¬ leaves g ∪ leaves h ⊆ a := by
    intro hs
    obtain ⟨x, hx⟩ := leaves_nonempty g
    exact Finset.disjoint_left.mp hd hx (ha (hs (Finset.mem_union_left _ hx)))
  simp [lineages, hn, hz]

 theorem dc_species_node (g l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    dc g (.node l r) = extra g (leaves l ∪ leaves r) + dc g l + dc g r := by
  unfold dc
  rw [clades, Finset.sum_insert (root_not_child_clades hd),
    Finset.sum_union (disjoint_clades hd)]
  omega

/-- Literal extra-lineage scores add under a shared binary join. Repeated
application proves score preservation for the kernel's common caterpillar. -/
 theorem dc_graft (g h s t : Tree α)
    (hd : Disjoint (leaves g) (leaves h))
    (hs : leaves s = leaves g) (ht : leaves t = leaves h) :
    dc (.node g h) (.node s t) = dc g s + dc h t := by
  have hst : Disjoint (leaves s) (leaves t) := by simpa [hs, ht] using hd
  rw [dc_species_node _ _ _ hst]
  have hroot : extra (.node g h) (leaves s ∪ leaves t) = 0 := by
    simp [extra, lineages, hs, ht]
  have hleft : dc (.node g h) s = dc g s := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold extra
    rw [lineages_node_left hd (hs ▸ clade_subset s ha)]
  have hright : dc (.node g h) t = dc h t := by
    apply Finset.sum_congr rfl
    intro a ha
    unfold extra
    rw [lineages_node_right hd (ht ▸ clade_subset t ha)]
  rw [hroot, hleft, hright]
  omega

 theorem total_graft (g h : ι → Tree α) (s t : Tree α)
    (hd : ∀ i, Disjoint (leaves (g i)) (leaves (h i)))
    (hs : ∀ i, leaves s = leaves (g i))
    (ht : ∀ i, leaves t = leaves (h i)) :
    total (fun i => .node (g i) (h i)) (.node s t) = total g s + total h t := by
  unfold total
  calc
    (∑ i, dc (.node (g i) (h i)) (.node s t)) =
        ∑ i, (dc (g i) s + dc (h i) t) := by
      exact Finset.sum_congr rfl (fun i _ => dc_graft _ _ _ _ (hd i) (hs i) (ht i))
    _ = _ := Finset.sum_add_distrib

/-- Exact optimization over an explicit product of local resolutions. -/
 theorem product_optimum {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j)) (best : ∀ j, β j)
    (hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ t ∈ allowed j, cost j (best j) ≤ cost j t) :
    (∀ j, best j ∈ allowed j) ∧
      ∀ t : (∀ j, β j), (∀ j, t j ∈ allowed j) →
        (∑ j, cost j (best j)) ≤ ∑ j, cost j (t j) := by
  constructor
  · exact hbest
  · intro t ht
    exact Finset.sum_le_sum (fun j _ => hmin j (t j) (ht j))

 theorem product_optimal_iff {J : Type*} [Fintype J] {β : J → Type*}
    (cost : ∀ j, β j → ℕ) (allowed : ∀ j, Set (β j))
    (best t : ∀ j, β j) (_hbest : ∀ j, best j ∈ allowed j)
    (hmin : ∀ j, ∀ u ∈ allowed j, cost j (best j) ≤ cost j u)
    (ht : ∀ j, t j ∈ allowed j) :
    (∑ j, cost j (t j)) = (∑ j, cost j (best j)) ↔
      ∀ j, cost j (t j) = cost j (best j) := by
  constructor
  · intro he j
    have hle : ∀ i, cost i (best i) ≤ cost i (t i) := fun i => hmin i (t i) (ht i)
    have hz : ∑ i, (cost i (t i) - cost i (best i)) = 0 := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i), he, Nat.sub_self]
    have hij := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j) (f := fun i => cost i (t i) - cost i (best i))
    have hj := hle j
    omega
  · intro he
    exact Finset.sum_congr rfl (fun j _ => he j)

end MdcKernelChallenge

namespace MdcKernelChallenge
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Cluster weight table underlying exact subset dynamic programming. -/
def weight (g : ι → Tree α) (a : Finset α) : ℕ := ∑ i, extra (g i) a

def treeWeight (w : Finset α → ℕ) (s : Tree α) : ℕ := ∑ a ∈ clades s, w a

 theorem total_eq_treeWeight (g : ι → Tree α) (s : Tree α) :
    total g s = treeWeight (weight g) s := by
  unfold total dc treeWeight weight
  exact Finset.sum_comm

 theorem treeWeight_node (w : Finset α → ℕ) (l r : Tree α)
    (hd : Disjoint (leaves l) (leaves r)) :
    treeWeight w (.node l r) =
      w (leaves l ∪ leaves r) + treeWeight w l + treeWeight w r := by
  unfold treeWeight
  rw [clades, Finset.sum_insert (root_not_child_clades hd),
    Finset.sum_union (disjoint_clades hd)]
  omega

/-- A lower certificate for every tree on a subset of `u`. The displayed
inequalities are exactly the singleton and split checks in a subset DP. -/
def Bellman (u : Finset α) (w p : Finset α → ℕ) : Prop :=
  (∀ x ∈ u, p {x} ≤ w {x}) ∧
  ∀ a b : Finset α, a.Nonempty → b.Nonempty → Disjoint a b →
    a ∪ b ⊆ u → p (a ∪ b) ≤ w (a ∪ b) + p a + p b

 theorem bellman_lower_bound (u : Finset α) (w p : Finset α → ℕ)
    (hp : Bellman u w p) (s : Tree α) (hs : Valid s) (hu : leaves s ⊆ u) :
    p (leaves s) ≤ treeWeight w s := by
  induction s with
  | leaf x =>
      have hx : x ∈ u := hu (by simp [leaves])
      simpa [leaves, treeWeight, clades] using hp.1 x hx
  | node l r ihl ihr =>
      obtain ⟨hl, hr, hd⟩ := hs
      have hlu : leaves l ⊆ u := Finset.subset_union_left.trans hu
      have hru : leaves r ⊆ u := Finset.subset_union_right.trans hu
      have hleft := ihl hl hlu
      have hright := ihr hr hru
      have hsplit := hp.2 (leaves l) (leaves r) (leaves_nonempty l)
        (leaves_nonempty r) hd hu
      rw [treeWeight_node w l r hd]
      exact hsplit.trans (by omega)

/-- A potential table and a literal tree attaining its root value certify an
exact local MDC optimum, not merely the consistency of an abstract score table. -/
 theorem bellman_mdc_certificate (u : Finset α) (g : ι → Tree α)
    (p : Finset α → ℕ) (hp : Bellman u (weight g) p)
    (s : Tree α) (_hs : Valid s) (_hleaves : leaves s = u)
    (hattain : total g s = p u) :
    ∀ t, Valid t → leaves t = u → total g s ≤ total g t := by
  intro t ht htu
  have hbound := bellman_lower_bound u (weight g) p hp t ht
    (htu ▸ Finset.Subset.refl u)
  rw [htu, ← total_eq_treeWeight g t] at hbound
  rw [hattain]
  exact hbound

/-- The number of ordered disjoint assignments of elements of a d-set to
left child, right child, or neither is exactly 3^d. -/
 theorem split_assignment_count (d : ℕ) :
    Fintype.card (Fin d → Fin 3) = 3 ^ d := by simp

end MdcKernelChallenge

namespace MdcKernelChallenge

/-- Three literal labelled triplets, used only to document the published
minimum-rooted-triplet-inconsistency boundary for incomplete inputs. -/
def triplet0 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
def triplet1 : Tree (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)
def triplet2 : Tree (Fin 3) := .node (.node (.leaf 1) (.leaf 2)) (.leaf 0)

 theorem triplet_dc_table :
    (dc triplet0 triplet0, dc triplet0 triplet1, dc triplet0 triplet2) =
      (0, 1, 1) := by decide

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
  induction s with
  | leaf x =>
    have hx : x ∈ u := by
      obtain ⟨z,hz⟩ := Finset.ne_empty_iff_nonempty.mp hn
      simpa [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1] using (Finset.mem_inter.mp hz).2
    simp [restrictTo, Valid, leaves, clades, hx]
  | node l r il ir =>
    obtain ⟨vl, vr, hd⟩ := hs
    rw [leaves, Finset.union_inter_distrib_right] at hn ⊢
    rw [restrictTo]
    have vanish : ∀ t : Tree α, leaves t ∩ u = ∅ → ∀ a ∈ clades t, a ∩ u = ∅ := by
      intro t h a ha
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxa,hxu⟩ := Finset.mem_inter.mp hx
      have he : x ∈ leaves t ∩ u := Finset.mem_inter.mpr ⟨clade_subset t ha hxa,hxu⟩
      simp [h] at he
    by_cases hl : leaves l ∩ u = ∅
    · rw [ite_eq_left hl, hl, Finset.empty_union]
      have hr : leaves r ∩ u ≠ ∅ := by simpa [hl] using hn
      obtain ⟨v,h,sub⟩ := ir vr hr
      refine ⟨v,h,?_⟩
      intro a ha ne
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl|ha|ha
      · rw [Finset.union_inter_distrib_right,hl,Finset.empty_union,← h]
        exact root_mem_clades _
      · exact (ne (vanish l hl a ha)).elim
      · exact sub a ha ne
    rw [ite_eq_right hl]
    obtain ⟨v,h,sub⟩ := il vl hl
    by_cases hr : leaves r ∩ u = ∅
    · rw [ite_eq_left hr, hr, Finset.union_empty]
      refine ⟨v,h,?_⟩
      intro a ha ne
      simp only [clades, Finset.mem_insert, Finset.mem_union] at ha
      rcases ha with rfl|ha|ha
      · rw [Finset.union_inter_distrib_right,hr,Finset.union_empty,← h]
        exact root_mem_clades _
      · exact sub a ha ne
      · exact (ne (vanish r hr a ha)).elim
    rw [ite_eq_right hr]
    obtain ⟨w,g,sub'⟩ := ir vr hr
    have hd' : Disjoint (leaves (restrictTo u l)) (leaves (restrictTo u r)) := by
      rw [h,g]
      exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨⟨v,w,hd'⟩,by rw [leaves,h,g],?_⟩
    intro a ha ne
    simp only [clades, Finset.mem_insert, Finset.mem_union] at ha ⊢
    rcases ha with rfl|ha|ha
    · exact Or.inl (by rw [Finset.union_inter_distrib_right,h,g])
    · exact Or.inr (Or.inl (sub a ha ne))
    · exact Or.inr (Or.inr (sub' a ha ne))

 theorem clade_laminar (s : Tree α) (hs : Valid s) {a b : Finset α}
    (ha : a ∈ clades s) (hb : b ∈ clades s) : a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
  induction s with
  | leaf x =>
    simp only [clades,Finset.mem_singleton] at ha hb
    exact Or.inl (by rw [ha,hb])
  | node l r il ir =>
    obtain ⟨vl,vr,hd⟩ := hs
    have sa := clade_subset (.node l r) ha
    have sb := clade_subset (.node l r) hb
    simp only [clades, Finset.mem_insert, Finset.mem_union] at ha hb
    rcases ha with rfl|ha|ha
    · exact Or.inr (Or.inl sb)
    · rcases hb with rfl|hb|hb
      · exact Or.inl sa
      · exact il vl ha hb
      · exact Or.inr (Or.inr (hd.mono (clade_subset l ha) (clade_subset r hb)))
    · rcases hb with rfl|hb|hb
      · exact Or.inl sa
      · exact Or.inr (Or.inr (hd.symm.mono (clade_subset r ha) (clade_subset l hb)))
      · exact ir vr ha hb

def mixedBelow (g : Tree α) (a v : Finset α) : Finset (Finset α) :=
  (clades g).filter fun b => b ⊂ v ∧ ¬ Disjoint a b ∧ ¬ b ⊆ a

 theorem mixed_budget (g t : Tree α) (hg : Valid g) (ht : Valid t)
    (he : leaves t = leaves g) (a : Finset α) (ha : a ∈ clades t) :
    ∃ v ∈ clades g, a ⊆ v ∧ (mixedBelow g a v).card ≤ dc g t := by
  let cand := (clades g).filter fun v => a ⊆ v
  have hn : cand.Nonempty :=
    ⟨leaves g, Finset.mem_filter.mpr ⟨root_mem_clades _, he ▸ clade_subset t ha⟩⟩
  obtain ⟨v,hv,hl⟩ := Finset.exists_min_image cand Finset.card hn
  obtain ⟨hv',hav⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hv',hav,?_⟩
  have sub : mixedBelow g a v ⊆ clades g \ clades t := by
    intro b hb
    obtain ⟨hbg,hbv,nd,ns⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_sdiff.mpr ⟨hbg,?_⟩
    intro hbt
    rcases clade_laminar t ht ha hbt with h|h|h
    · exact (Finset.card_lt_card hbv).not_ge (hl b (Finset.mem_filter.mpr ⟨hbg,h⟩))
    · exact ns h
    · exact nd h
  have eq : (clades g).card = (clades t).card := by
    have cg := clades_card g hg
    have ct := clades_card t ht
    rw [he] at ct
    omega
  have rev : (clades g \ clades t).card = (clades t \ clades g).card := by
    rw [← Finset.card_sdiff_add_card_inter (clades g) (clades t),
      ← Finset.card_sdiff_add_card_inter (clades t) (clades g),Finset.inter_comm] at eq
    omega
  exact (Finset.card_le_card sub).trans (rev ▸ missing_clades_le_dc g t he)

 theorem anchor_frontier (g s : Tree α) (hg : Valid g) (hs : Valid s)
    (hc : leaves g ⊆ leaves s) (a : Finset α) (ha : a ∈ clades s)
    (hn : a ∩ leaves g ≠ ∅) :
    ∃ v ∈ clades g, a ∩ leaves g ⊆ v ∧
      (mixedBelow g (a ∩ leaves g) v).card ≤ dc g (restrictTo (leaves g) s) := by
  have he := Finset.inter_eq_right.mpr hc
  have ne : leaves s ∩ leaves g ≠ ∅ := by rw [he]; exact (leaves_nonempty g).ne_empty
  obtain ⟨v,e,h⟩ := restriction_spec (leaves g) s hs ne
  exact mixed_budget g _ hg v (e.trans he) _ (h a ha hn)

 theorem anchor_average {ι : Type*} (f : ι → ℕ) (w : Finset ι)
    (hn : w.Nonempty) (k : ℕ) (h : ∑ i ∈ w, f i ≤ k) :
    ∃ i ∈ w, f i ≤ k / w.card := by
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image w f hn
  refine ⟨i,hi,(Nat.le_div_iff_mul_le (Finset.card_pos.mpr hn)).mpr ?_⟩
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum hle).trans h


def inducedCost (g t : Tree α) : ℕ :=
  if leaves t ∩ leaves g = ∅ then 0 else dc g (restrictTo (leaves g) t)

 theorem induced_join (g l r : Tree α) (hs : Valid (.node l r)) :
    inducedCost g (.node l r) = inducedCost g l + inducedCost g r +
      if leaves l ∩ leaves g = ∅ ∨ leaves r ∩ leaves g = ∅ then 0
      else extra g ((leaves l ∪ leaves r) ∩ leaves g) := by
  obtain ⟨vl,vr,hd⟩ := hs
  unfold inducedCost
  rw [leaves,Finset.union_inter_distrib_right,restrictTo]
  by_cases hl : leaves l ∩ leaves g = ∅
  · simp [hl]
  by_cases hr : leaves r ∩ leaves g = ∅
  · simp [hr,hl]
  have hn : leaves l ∩ leaves g ∪ leaves r ∩ leaves g ≠ ∅ := by
    intro he
    exact hl (Finset.union_eq_empty.mp he).1
  obtain ⟨_,el,_⟩ := restriction_spec _ l vl hl
  obtain ⟨_,er,_⟩ := restriction_spec _ r vr hr
  have hdis : Disjoint (leaves (restrictTo (leaves g) l)) (leaves (restrictTo (leaves g) r)) := by
    rw [el,er]
    exact hd.mono Finset.inter_subset_left Finset.inter_subset_left
  simp only [hn,hl,hr,or_self,ite_false]
  rw [dc_species_node _ _ _ hdis,el,er]
  omega

end MdcKernelChallenge

namespace MdcKernelChallenge

variable {α : Type*} [DecidableEq α]

/-- Cost on the terminal edges of the observed species tree. -/
def terminalCost (g : Tree α) : ℕ :=
  ∑ x ∈ leaves g, extra g {x}

theorem singleton_clade (s : Tree α) (x : α) (hx : x ∈ leaves s) :
    {x} ∈ clades s := by
  induction s with
  | leaf y =>
    have e : x = y := by simpa [leaves] using hx
    simp [clades, e]
  | node l r il ir =>
    rw [leaves] at hx
    rw [clades]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp il ir)

theorem representative_exists (g : Tree α) (u : Finset α) (hu : u.Nonempty)
    (sub : u ⊆ leaves g) :
    ∃ t : Tree α, Valid t ∧ leaves t = u ∧ ∀ a, lineages t a ≤ lineages g a := by
  induction g generalizing u with
  | leaf x =>
    have e : u = {x} := by
      obtain ⟨y, hy⟩ := hu
      have h : y = x := Finset.mem_singleton.mp (sub hy)
      exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (h ▸ hy))
    exact ⟨.leaf x, trivial, e.symm, fun _ => le_rfl⟩
  | node l r il ir =>
    rw [leaves] at sub
    by_cases hl : u ⊆ leaves l
    · obtain ⟨t, vt, et, ht⟩ := il u hu hl
      refine ⟨t, vt, et, fun a => ?_⟩
      rw [lineages]
      split
      next ha => exact le_of_eq (lineages_of_subset t a (et ▸ sub.trans ha))
      next => exact (ht a).trans (Nat.le_add_right _ _)
    by_cases hr : Disjoint u (leaves l)
    · have hs : u ⊆ leaves r := by
        intro x hx
        exact (Finset.mem_union.mp (sub hx)).resolve_left (Finset.disjoint_left.mp hr hx)
      obtain ⟨t, vt, et, ht⟩ := ir u hu hs
      refine ⟨t, vt, et, fun a => ?_⟩
      rw [lineages]
      split
      next ha => exact le_of_eq (lineages_of_subset t a (et ▸ sub.trans ha))
      next => exact (ht a).trans (Nat.le_add_left _ _)
    have left : (u ∩ leaves l).Nonempty := by
      obtain ⟨x, h, h'⟩ := Finset.not_disjoint_iff.mp hr
      exact ⟨x, Finset.mem_inter.mpr ⟨h, h'⟩⟩
    have right : (u \ leaves l).Nonempty := Finset.sdiff_nonempty.mpr hl
    have rs : u \ leaves l ⊆ leaves r := by
      intro x hx
      obtain ⟨h, nh⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (sub h)).resolve_left nh
    obtain ⟨a, va, ea, ha⟩ := il _ left Finset.inter_subset_right
    obtain ⟨b, vb, eb, hb⟩ := ir _ right rs
    have d : Disjoint (leaves a) (leaves b) := by
      rw [ea, eb]
      exact Finset.disjoint_left.mpr fun _ x y =>
        (Finset.mem_sdiff.mp y).2 (Finset.mem_inter.mp x).2
    have e : leaves a ∪ leaves b = u := by
      rw [ea, eb]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    refine ⟨.node a b, ⟨va, vb, d⟩, e, fun q => ?_⟩
    rw [lineages, lineages, e]
    by_cases h : leaves l ∪ leaves r ⊆ q
    · rw [ite_eq_left h, ite_eq_left (sub.trans h)]
    rw [ite_eq_right h]
    split
    next hq =>
      have hq' : (q ∩ leaves (.node l r)).Nonempty := by
        obtain ⟨x, hx⟩ := hu
        exact ⟨x, Finset.mem_inter.mpr ⟨hq hx, sub hx⟩⟩
      have hz : lineages (.node l r) q ≠ 0 := by
        intro hz
        obtain ⟨x, hx⟩ := hq'
        exact Finset.disjoint_left.mp ((lineages_zero_iff _ _).mp hz)
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      rw [lineages, ite_eq_right h] at hz
      omega
    next => exact Nat.add_le_add (ha q) (hb q)

theorem representative_cost (g t s : Tree α) (ht : Valid t)
    (he : leaves t = leaves g) (hd : ∀ a, lineages t a ≤ lineages g a)
    (hs : leaves s = leaves g) :
    dc t s + terminalCost g ≤ dc g s := by
  let d := fun a => extra g a - extra t a
  have cover : (leaves g).image (fun x => ({x} : Finset α)) ⊆ clades s := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact singleton_clade s x (hs.symm ▸ hx)
  have bound : terminalCost g ≤ ∑ a ∈ clades s, d a := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset cover)
    rw [Finset.sum_image]
    · apply le_of_eq
      unfold terminalCost
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hl := lineages_clade t ht (singleton_clade t x (he.symm ▸ hx))
      simp [d, extra, hl]
    · intro x _ y _ heq
      simpa using heq
  refine le_trans (Nat.add_le_add_left bound _) ?_
  unfold dc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have h : extra t a ≤ extra g a := Nat.sub_le_sub_right (hd a) 1
  exact le_of_eq (Nat.add_sub_of_le h)

theorem multicopy_frontier (g : Tree α) :
    ∃ t : Tree α, Valid t ∧ leaves t = leaves g ∧
      ∀ s, Valid s → leaves g ⊆ leaves s →
        ∀ a ∈ clades s, a ∩ leaves g ≠ ∅ →
        ∃ v ∈ clades t, a ∩ leaves g ⊆ v ∧
          (mixedBelow t (a ∩ leaves g) v).card + terminalCost g ≤ inducedCost g s := by
  obtain ⟨t, vt, et, ht⟩ := representative_exists g _ (leaves_nonempty g) (Finset.Subset.refl _)
  refine ⟨t, vt, et, fun s vs hc a ha hn => ?_⟩
  have eq : leaves s ∩ leaves g = leaves g := Finset.inter_eq_right.mpr hc
  have hne := Finset.ne_empty_iff_nonempty.mpr (leaves_nonempty g)
  have ne : leaves s ∩ leaves g ≠ ∅ := by rw [eq]; exact hne
  have er := (restriction_spec _ s vs ne).2.1.trans eq
  have hh := anchor_frontier t s vt vs (et.symm ▸ hc) a ha (et.symm ▸ hn)
  rw [et] at hh
  obtain ⟨v, hv, h, b⟩ := hh
  rw [inducedCost, ite_eq_right ne]
  exact ⟨v, hv, h, (Nat.add_le_add_right b _).trans (representative_cost g t _ vt et ht er)⟩

theorem induced_leaf (g : Tree α) (x : α) :
    inducedCost g (.leaf x) = if x ∈ leaves g then extra g {x} else 0 := by
  by_cases hx : x ∈ leaves g
  · simp [inducedCost, leaves, hx, restrictTo, dc, clades]
  · simp [inducedCost, leaves, hx]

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
  choose t ht using fun i => multicopy_frontier (g i)
  refine ⟨t, fun i => ⟨(ht i).1, (ht i).2.1⟩, fun s vs hc k hk => ?_⟩
  have each (i : ι) : terminalCost (g i) ≤ inducedCost (g i) s := by
    have ne : leaves s ∩ leaves (g i) ≠ ∅ := by
      rw [Finset.inter_eq_right.mpr (hc i)]
      exact Finset.ne_empty_iff_nonempty.mpr (leaves_nonempty _)
    obtain ⟨_, _, _, h⟩ := (ht i).2.2 s vs (hc i) _ (root_mem_clades _) ne
    exact (Nat.le_add_left _ _).trans h
  let r := fun i => inducedCost (g i) s - terminalCost (g i)
  have eq : (∑ i, r i) + (∑ i, terminalCost (g i)) = ∑ i, inducedCost (g i) s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (each i)
  have sub : ∑ i ∈ w, r i ≤ ∑ i, r i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨i, hi, hr⟩ := anchor_average r w hw
    (k - ∑ j, terminalCost (g j)) (by omega)
  refine ⟨by omega, i, hi, fun a ha hn => ?_⟩
  obtain ⟨v, hv, hav, h⟩ := (ht i).2.2 s vs (hc i) a ha hn
  exact ⟨v, hv, hav, le_trans (Nat.le_sub_of_add_le h) hr⟩

theorem factor_power_sum {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ s, 1 ≤ q i) (b : ℕ) (hb : 2 ≤ b) :
    ∑ i ∈ s, b ^ q i ≤ b ^ ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, pow_add]
    have h : ∀ i ∈ s, 1 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    have pos : 1 ≤ ∑ i ∈ s, q i :=
      (h y hy).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
    have lower (n : ℕ) (hn : 1 ≤ n) : 2 ≤ b ^ n := by
      calc
        2 ≤ b ^ 1 := by simpa using hb
        _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn
    have hl := lower _ (hq x (Finset.mem_insert_self _ _))
    have hr := lower _ pos
    refine le_trans (Nat.add_le_add_left (ih h) _) ?_
    have hl' : 1 ≤ b ^ q x - 1 := by omega
    have hr' : 1 ≤ b ^ ∑ i ∈ s, q i - 1 := by omega
    have p := Nat.mul_le_mul hl' hr'
    rw [Nat.sub_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one] at p
    omega

end MdcKernelChallenge
