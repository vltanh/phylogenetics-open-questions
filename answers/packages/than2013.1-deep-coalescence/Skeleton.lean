import Profiles

/-! A skeleton keeps each internal vertex of a binary phylogenetic tree and
replaces each external taxon by an empty child slot. -/
namespace HeightProfile

inductive Skeleton where
  | empty
  | node (left right : Skeleton)
deriving DecidableEq, Repr

namespace Skeleton

def mass : Skeleton → Nat
  | .empty => 0
  | .node l r => l.mass+r.mass+1

def buds : Skeleton → Nat
  | .empty => 0
  | .node l r => if l = .empty ∧ r = .empty then 1 else l.buds+r.buds

def trim : Skeleton → Skeleton
  | .empty => .empty
  | .node l r => if l = .empty ∧ r = .empty then .empty else .node l.trim r.trim

theorem buds_pos (s : Skeleton) : s ≠ .empty → 0 < s.buds := by
  induction s with
  | empty => simp
  | node l r hl hr =>
    intro _
    simp only [buds]
    split
    · decide
    · rename_i h
      by_cases a : l = .empty
      · have b : r ≠ .empty := fun e => h ⟨a,e⟩
        have := hr b; omega
      · have := hl a; omega

theorem accounting_trim (s : Skeleton) : s.trim.mass+s.buds=s.mass := by
  induction s with
  | empty => rfl
  | node l r hl hr =>
    by_cases e : l = .empty ∧ r = .empty
    · obtain ⟨rfl,rfl⟩ := e; decide
    · simp only [trim, buds, if_neg e, mass]; omega

theorem bud_capacity (s : Skeleton) : 2*s.buds ≤ s.mass+1 := by
  induction s with
  | empty => decide
  | node l r hl hr =>
    by_cases e : l = .empty ∧ r = .empty
    · obtain ⟨rfl,rfl⟩ := e; decide
    · simp only [buds, if_neg e, mass]; omega

theorem trim_buds_le (s : Skeleton) : s.trim.buds ≤ s.buds := by
  induction s with
  | empty => decide
  | node l r hl hr =>
    by_cases e : l = .empty ∧ r = .empty
    · obtain ⟨rfl,rfl⟩ := e; decide
    · have pos := buds_pos (.node l r) (by simp)
      simp only [trim, if_neg e, buds] at *
      split <;> omega

/-- All intermediate layer widths can be realized on *each* fixed higher core. -/
theorem sprout (s : Skeleton) (k : Nat) (low : s.buds ≤ k) (high : k ≤ s.mass+1) :
    ∃ u : Skeleton, u.trim = s ∧ u.buds = k := by
  induction s generalizing k with
  | empty =>
    change k ≤ 1 at high
    cases k with
    | zero => exact ⟨.empty,rfl,rfl⟩
    | succ k =>
      have : k=0 := by omega
      subst k; exact ⟨.node .empty .empty,rfl,rfl⟩
  | node l r hl hr =>
    have boundL := bud_capacity l
    have boundR := bud_capacity r
    have positive := buds_pos (.node l r) (by simp)
    have sumlo : l.buds+r.buds ≤ k := by
      by_cases e : l = .empty ∧ r = .empty
      · obtain ⟨rfl,rfl⟩ := e; simp [buds]
      · simpa [buds,e] using low
    change k ≤ l.mass+r.mass+1+1 at high
    let a := max l.buds (k-(r.mass+1))
    have ha : l.buds ≤ a := Nat.le_max_left _ _
    have ha' : a ≤ l.mass+1 := by dsimp [a]; omega
    have hb : r.buds ≤ k-a := by dsimp [a]; omega
    have hb' : k-a ≤ r.mass+1 := by dsimp [a]; omega
    obtain ⟨x,tx,bx⟩ := hl a ha ha'
    obtain ⟨y,ty,by'⟩ := hr (k-a) hb hb'
    have ak : a ≤ k := by dsimp [a]; omega
    have ne : ¬(x=.empty ∧ y=.empty) := by
      rintro ⟨rfl,rfl⟩
      change 0=a at bx
      change 0=k-a at by'
      omega
    exact ⟨.node x y, by simp [trim,ne,tx,ty], by simp [buds,ne,bx,by']; omega⟩

end Skeleton

inductive Layers : Skeleton → List Nat → Prop where
  | empty : Layers .empty []
  | cons {u : Skeleton} {xs : List Nat} (h : u ≠ .empty) (ht : Layers u.trim xs) :
      Layers u (u.buds :: xs)

inductive Admissible : List Nat → Prop where
  | empty : Admissible []
  | cons {xs : List Nat} {k : Nat} (tail : Admissible xs) (pos : 0 < k)
      (down : xs.headD 0 ≤ k) (slots : k ≤ xs.sum + 1) : Admissible (k :: xs)

theorem Layers.mass_eq {s : Skeleton} {xs : List Nat} (h : Layers s xs) :
    s.mass = xs.sum := by
  induction h with
  | empty => rfl
  | @cons u xs _ _ ih =>
    have := u.accounting_trim
    simp only [List.sum_cons]; omega

theorem Layers.buds_eq {s : Skeleton} {xs : List Nat} (h : Layers s xs) :
    s.buds = xs.headD 0 := by cases h <;> rfl

theorem profile_iff (xs : List Nat) : (∃ s, Layers s xs) ↔ Admissible xs := by
  constructor
  · rintro ⟨s,h⟩
    induction h with
    | empty => exact .empty
    | @cons u tail ne ht ih =>
      have ha := u.accounting_trim
      have hc := u.bud_capacity
      have hh := ht.mass_eq
      exact .cons ih (u.buds_pos ne) (ht.buds_eq ▸ u.trim_buds_le) (by omega)
  · intro h
    induction h with
    | empty => exact ⟨.empty,.empty⟩
    | cons _ pos down slots ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨u,hu,hk⟩ := s.sprout _ (by rwa [hs.buds_eq]) (by rwa [hs.mass_eq])
      have ne : u ≠ .empty := by
        intro e; subst u; change 0 = _ at hk; omega
      exact ⟨u, hk ▸ Layers.cons ne (hu ▸ hs)⟩

end HeightProfile
