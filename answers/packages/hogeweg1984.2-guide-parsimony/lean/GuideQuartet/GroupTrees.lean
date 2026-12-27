module
public import GuideQuartet.Defs

@[expose] public section
namespace GuideQuartet
open Finset

def groupLeaf (g i : ℕ) : Tree := .leaf (4*g + i)

def groupBlock (g : ℕ) : Finset ℕ := {4*g, 4*g+1, 4*g+2, 4*g+3}

def wrongGroup (g : ℕ) : Tree :=
  .join (.join (.join (groupLeaf g 0) (groupLeaf g 2)) (groupLeaf g 1)) (groupLeaf g 3)

def balancedGroup (g : ℕ) (h : Shape) : Tree :=
  if h = 0 then
    .join (.join (groupLeaf g 0) (groupLeaf g 1)) (.join (groupLeaf g 2) (groupLeaf g 3))
  else if h = 1 then
    .join (.join (groupLeaf g 0) (groupLeaf g 2)) (.join (groupLeaf g 1) (groupLeaf g 3))
  else
    .join (.join (groupLeaf g 0) (groupLeaf g 3)) (.join (groupLeaf g 1) (groupLeaf g 2))

def combineGroups (q : ℕ → Tree) : ℕ → Tree
  | 0 => .leaf 0
  | 1 => q 0
  | m+2 => .join (combineGroups q (m+1)) (q (m+1))

theorem leaves_nonempty (t : Tree) : (leaves t).Nonempty := by
  induction t with
  | leaf i => simp [leaves]
  | join l r hl _ => exact hl.mono subset_union_left

theorem mem_groupBlock {g i : ℕ} : i ∈ groupBlock g ↔ i / 4 = g := by
  simp [groupBlock]
  omega

theorem groupBlock_card (g : ℕ) : (groupBlock g).card = 4 := by
  simp [groupBlock, card_insert_of_notMem,
    show 4*g ∉ ({4*g+1, 4*g+2, 4*g+3} : Finset ℕ) by simp,
    show 4*g+1 ∉ ({4*g+2, 4*g+3} : Finset ℕ) by simp,
    show 4*g+2 ≠ 4*g+3 by omega]

theorem leaves_wrongGroup (g : ℕ) : leaves (wrongGroup g) = groupBlock g := by
  ext i
  simp [wrongGroup, groupLeaf, leaves, groupBlock, or_comm, or_left_comm]

theorem leaves_balancedGroup (g : ℕ) (h : Shape) :
    leaves (balancedGroup g h) = groupBlock g := by
  fin_cases h <;> ext i <;>
    simp [balancedGroup, groupLeaf, leaves, groupBlock, or_assoc, or_comm, or_left_comm]

theorem wellFormed_wrongGroup (g : ℕ) : wellFormed (wrongGroup g) := by
  simp [wellFormed, wrongGroup, groupLeaf, leaves, disjoint_left]

theorem wellFormed_balancedGroup (g : ℕ) (h : Shape) : wellFormed (balancedGroup g h) := by
  fin_cases h <;> simp [balancedGroup, groupLeaf, wellFormed, leaves, disjoint_left] <;> omega

theorem leaves_combineGroups (q : ℕ → Tree) (hq : ∀ g, leaves (q g) = groupBlock g)
    (m : ℕ) (hm : 0 < m) : leaves (combineGroups q m) = range (4*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [combineGroups, hq]
      ext i
      simp [mem_groupBlock]
    | succ m =>
      rw [combineGroups, leaves, ih (by omega), hq]
      ext i
      simp [mem_groupBlock]
      omega

theorem wellFormed_combineGroups (q : ℕ → Tree)
    (hq : ∀ g, leaves (q g) = groupBlock g) (hw : ∀ g, wellFormed (q g))
    (m : ℕ) : wellFormed (combineGroups q m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => exact hw 0
    | succ m =>
      refine ⟨ih, hw _, ?_⟩
      rw [leaves_combineGroups q hq (m+1) (by omega), hq]
      rw [disjoint_left]
      intro i hi hj
      simp only [mem_range] at hi
      simp only [mem_groupBlock] at hj
      omega

theorem fitch_of_constant (site : Site) (t : Tree) (c : Bool)
    (hc : ∀ i ∈ leaves t, site i = c) : fitch site t = ({c}, 0) := by
  induction t with
  | leaf i => simp [fitch, hc i (by simp [leaves])]
  | join a b ha hb =>
    have ea := ha (fun i hi => hc i (by simp [leaves, hi]))
    have eb := hb (fun i hi => hc i (by simp [leaves, hi]))
    simp [fitch, ea, eb]

theorem constant_of_fitch_zero (site : Site) (t : Tree) (hz : (fitch site t).2 = 0) :
    ∃ c : Bool, (fitch site t).1 = {c} ∧ ∀ i ∈ leaves t, site i = c := by
  induction t with
  | leaf i => exact ⟨site i, rfl, by simp [leaves]⟩
  | join a b ha hb =>
    unfold fitch at hz
    dsimp at hz
    split at hz
    · rename_i h
      obtain ⟨c, ec, hc⟩ := ha (by omega)
      obtain ⟨d, ed, hd⟩ := hb (by omega)
      rw [ec, ed] at h
      obtain ⟨x, hx⟩ := h
      have he : c = d := by simp at hx; exact hx.1.symm.trans hx.2
      subst d
      refine ⟨c, ?_, ?_⟩
      · simp [fitch, ec, ed]
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact hc i hi
        · exact hd i hi
    · omega

theorem fitch_pos_of_different (site : Site) (t : Tree) {i j : ℕ}
    (hi : i ∈ leaves t) (hj : j ∈ leaves t) (hd : site i ≠ site j) :
    0 < (fitch site t).2 := by
  by_contra! hn
  obtain ⟨_, _, hc⟩ := constant_of_fitch_zero site t (by omega)
  exact hd ((hc i hi).trans (hc j hj).symm)

end GuideQuartet
