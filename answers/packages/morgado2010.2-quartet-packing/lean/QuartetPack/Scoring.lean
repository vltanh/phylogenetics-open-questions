module
public import QuartetPack.Packing
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetPack
open Finset
open scoped Classical

open Zone
variable {X : Type*} {H K : Set (Set X)} {A B : Set X}

theorem incident (a b c d : Zone) :
    bit (award a b c d) + 3 * bit (both a b c d) =
      incidence left right a b c d + incidence left right c d a b +
      incidence right left a b c d + incidence right left c d a b := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [incidence, award, crosses, both, bit]

theorem extendSeen (ha : Subtree H A) (B : Set X) (z : X → Zone) (u v : Zone)
    (l : ∀ x, z x = u ↔ x ∈ A) (r : ∀ x, z x = v ↔ x ∈ B) (a b c d : X) :
    seen H (A ∪ B) a b c d ↔ seen H A a b c d ∨ crosses u v (z a) (z b) (z c) (z d) := by
  simp only [seen, crosses, ne_eq, l, r, Set.mem_union]
  constructor
  · rintro ⟨p, e⟩
    by_cases q : c ∈ A ∨ d ∈ A
    · exact Or.inl ⟨p, q⟩
    obtain ⟨S, hs, x, y, _, _⟩ := p
    right
    exact ⟨ha.inside _ hs x, ha.inside _ hs y, by tauto⟩
  · rintro (⟨p, e⟩ | ⟨x, y, i, j, q⟩)
    · exact ⟨p, by tauto⟩
    · exact ⟨⟨A, ha.top, x, y, i, j⟩, by tauto⟩

theorem joinSeen (H K : Set (Set X)) (S : Set X) (a b c d : X) :
    seen (insert S (H ∪ K)) S a b c d ↔ seen H S a b c d ∨ seen K S a b c d := by
  constructor
  · rintro ⟨⟨T, rfl | ht | ht, x, y, i, j⟩, e⟩
    · tauto
    · exact Or.inl ⟨⟨T, ht, x, y, i, j⟩, e⟩
    · exact Or.inr ⟨⟨T, ht, x, y, i, j⟩, e⟩
  · rintro (⟨⟨T, ht, x, y, i, j⟩, e⟩ | ⟨⟨T, ht, x, y, i, j⟩, e⟩)
    · exact ⟨⟨T, Or.inr (Or.inl ht), x, y, i, j⟩, e⟩
    · exact ⟨⟨T, Or.inr (Or.inr ht), x, y, i, j⟩, e⟩

theorem earlier (ha : Subtree H A) (z : X → Zone) (u : Zone)
    (l : ∀ x, z x = u ↔ x ∈ A) (a b c d : X) (e : earns H A a b c d) :
    (z a = u ∧ z b = u ∧ (z c = u ∨ z d = u)) ∨
    (z c = u ∧ z d = u ∧ (z a = u ∨ z b = u)) := by
  simp only [l]
  rcases e with ⟨⟨S, hs, x, y, _, _⟩, p⟩ | ⟨⟨S, hs, x, y, _, _⟩, p⟩
  · exact Or.inl ⟨ha.inside _ hs x, ha.inside _ hs y, p⟩
  · exact Or.inr ⟨ha.inside _ hs x, ha.inside _ hs y, p⟩

theorem sumBit (p q r : Prop) (pq : p → ¬q) (pr : p → ¬r) (qr : q → ¬r) :
    bit (p ∨ q ∨ r) = bit p + bit q + bit r := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;> simp_all [bit]

theorem scoring (ha : Subtree H A) (hb : Subtree K B) (dis : Disjoint A B) (a b c d : X) :
    bit (earns (insert (A ∪ B) (H ∪ K)) (A ∪ B) a b c d) =
      bit (earns H A a b c d) + bit (earns K B a b c d) +
      bit (award (atNode A B a) (atNode A B b) (atNode A B c) (atNode A B d)) := by
  let z := atNode A B
  have l (x : X) : z x = left ↔ x ∈ A := by
    simp [z, atNode]; split_ifs <;> simp_all
  have r (x : X) : z x = right ↔ x ∈ B := by
    by_cases e : x ∈ A
    · simp [z, atNode, e, Set.disjoint_left.mp dis e]
    · simp [z, atNode, e]
  have main : earns (insert (A ∪ B) (H ∪ K)) (A ∪ B) a b c d ↔
      earns H A a b c d ∨ earns K B a b c d ∨ award (z a) (z b) (z c) (z d) := by
    have rev (i j k t : X) := extendSeen hb A z right left r l i j k t
    simp only [Set.union_comm B A] at rev
    simp only [earns, joinSeen, extendSeen ha B z left right l r, rev, award]
    tauto
  rw [main]
  have hl := earlier ha z left l a b c d
  have hr := earlier hb z right r a b c d
  apply sumBit
  · intro p q
    specialize hl p
    specialize hr q
    grind
  · intro p
    specialize hl p
    unfold award crosses
    grind
  · intro q
    specialize hr q
    unfold award crosses
    grind

end QuartetPack
