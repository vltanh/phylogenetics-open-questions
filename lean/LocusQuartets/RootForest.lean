module

public import LocusQuartets.RootEnumeration
public import Mathlib.Data.Finset.Prod

@[expose] public noncomputable section

namespace LocusQuartets.Root

open scoped Classical

/-- A forest of extant gene lineages. Each represents a tree of completed
mergers, with no initial lineage shared between trees. -/
structure Forest (F : Finset Tree) : Prop where
  valid : ∀ t ∈ F, t.On t.mask
  disjoint : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (lineages x.mask) (lineages y.mask)

def orderedJoin (x y : Tree) : Tree :=
  if x.mask < y.mask then .join x y else .join y x

def step (F : Finset Tree) (x y : Tree) : Finset Tree :=
  insert (orderedJoin x y) ((F.erase x).erase y)

/-- Uniform choice of an ordered pair. The order is forgotten at the join. -/
def pairEval (f : Tree → ℝ) : ℕ → Finset Tree → ℝ
  | 0, _ => 0
  | 1, F => ∑ t ∈ F, f t
  | n+2, F => (∑ p ∈ F.offDiag, pairEval f (n+1) (step F p.1 p.2)) / F.offDiag.card

def initial (m : ℕ) : Finset Tree :=
  (lineages m).image (fun i => Tree.leaf (2^i))

theorem Tree.On.mask_eq {t : Tree} {m : ℕ} (h : t.On m) : t.mask = m :=
  shape_mask (shapes_iff.mpr h)

theorem Forest.mask_ne {F : Finset Tree} {x y : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) : x.mask ≠ y.mask := by
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
  have hd := h.disjoint x hx y hy hne
  intro he
  rw [← he, disjoint_self] at hd
  exact ((lineages_nonempty _).mpr (h.valid x hx).pos).ne_empty hd

theorem ordered_mask (x y : Tree) : (orderedJoin x y).mask = x.mask ||| y.mask := by
  unfold orderedJoin
  split
  · rfl
  · exact Nat.or_comm _ _

theorem ordered_valid {F : Finset Tree} {x y : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) : (orderedJoin x y).On (orderedJoin x y).mask := by
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
  have hd := h.disjoint x hx y hy hne
  unfold orderedJoin
  split
  next hxy => exact .join hxy hd (lineages_union _ _).symm (h.valid x hx) (h.valid y hy)
  next hxy =>
    exact .join (lt_of_le_of_ne (le_of_not_gt hxy) (h.mask_ne hp).symm) hd.symm
      (lineages_union _ _).symm (h.valid y hy) (h.valid x hx)

theorem ordered_disjoint {F : Finset Tree} {x y t : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) (ht : t ∈ (F.erase x).erase y) :
    Disjoint (lineages (orderedJoin x y).mask) (lineages t.mask) := by
  obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
  obtain ⟨hty, ht⟩ := Finset.mem_erase.mp ht
  obtain ⟨htx, ht⟩ := Finset.mem_erase.mp ht
  rw [ordered_mask, lineages_union, Finset.disjoint_union_left]
  exact ⟨h.disjoint _ hx _ ht htx.symm, h.disjoint _ hy _ ht hty.symm⟩

theorem Forest.step {F : Finset Tree} {x y : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) : Forest (step F x y) := by
  constructor
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ordered_valid h hp
    · exact h.valid _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
  · intro l hl r hr hne
    rcases Finset.mem_insert.mp hl with rfl|hl <;>
      rcases Finset.mem_insert.mp hr with rfl|hr
    · exact (hne rfl).elim
    · exact ordered_disjoint h hp hr
    · exact (ordered_disjoint h hp hl).symm
    exact h.disjoint _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
      _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)) hne

theorem step_card {F : Finset Tree} {x y : Tree} (h : Forest F)
    (hp : (x,y) ∈ F.offDiag) : (step F x y).card + 1 = F.card := by
  have hn : orderedJoin x y ∉ (F.erase x).erase y := by
    intro ht
    have hd := ordered_disjoint h hp ht
    rw [disjoint_self] at hd
    exact ((lineages_nonempty _).mpr (ordered_valid h hp).pos).ne_empty hd
  obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hp
  rw [step, Finset.card_insert_of_notMem hn,
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),
    Finset.card_erase_add_one hx]

theorem initial_forest (m : ℕ) : Forest (initial m) := by
  constructor
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    apply Tree.On.leaf
    simp [Tree.mask, lineages]
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have h : i ≠ j := by rintro rfl; contradiction
    simp [Tree.mask, lineages, h]

theorem initial_card (m : ℕ) : (initial m).card = size m := by
  rw [initial, Finset.card_image_of_injective, lineages_card]
  intro i j hij
  exact Nat.pow_right_injective (by decide : (1:ℕ) < 2) (Tree.leaf.inj hij)

end LocusQuartets.Root
