module

public import SparseMasn.Ancestors
public import Mathlib.Data.Nat.Find

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


theorem Grammar.Represents.closed (h : G.Represents N) : Closed G := by
  rintro u a b (e|e)
  · exact h.2.2.2.2 _ _ _ e
  · exact (h.2.2.2.2 _ _ _ e).symm

theorem Fork.swap (f : Fork G u a b) : Fork G u b a := Or.symm f

theorem Accepts.fork (f : Fork G u a b) (nt : T ≠ .empty) (nu : U ≠ .empty)
    (h : Accepts G a T) (k : Accepts G b U) : Accepts G u (.join T U) :=
  f.elim (fun e => .join e nt nu h k) (fun e => .swapped e nt nu h k)

theorem Accepts.combine (co : Closed G) (f : Fork G u a b) (h : Accepts G a T)
    (k : Accepts G b U) : Accepts G u (T.combine U) := by
  by_cases nt : T = .empty
  · subst T
    rw [Tree.empty_left]
    exact .descend (co f).2 k
  by_cases nu : U = .empty
  · subst U
    rw [Tree.empty_right]
    exact .descend (co f).1 h
  rw [Tree.combine_of_ne nt nu]
  exact .fork f nt nu h k

theorem Tree.count_combine : (T.combine U).leafCount = T.leafCount + U.leafCount := by
  cases T <;> cases U <;> simp [Tree.combine,Tree.leafCount]

theorem Accepts.lift (r : Reaches G.Edge u a) (h : Accepts G a T) : Accepts G u T :=
  r.induct (P := fun x => Accepts G x T) h (fun e ih => .descend e ih)

theorem Accepts.view (h : Accepts G u T) :
    T = .empty ∨ (∃ i, T = .leaf i ∧ G.literal u = some i) ∨
    (∃ a, G.Edge u a ∧ Accepts G a T) ∨
    ∃ a b X Y, T = .join X Y ∧ Fork G u a b ∧ X ≠ .empty ∧ Y ≠ .empty ∧
      Accepts G a X ∧ Accepts G b Y := by
  cases h with
  | empty => exact .inl rfl
  | literal e => exact .inr (.inl ⟨_,rfl,e⟩)
  | descend e h => exact .inr (.inr (.inl ⟨_,e,h⟩))
  | join f x y l r => exact .inr (.inr (.inr ⟨_,_,_,_,rfl,.inl f,x,y,l,r⟩))
  | swapped f x y l r => exact .inr (.inr (.inr ⟨_,_,_,_,rfl,.inr f,x,y,l,r⟩))

theorem Accepts.limit (valid : N.Valid) (rep : G.Represents N) (h : Accepts G u T) :
    T.leafCount ≤ 2 ^ #(N.descendants u.1) := by
  have lt : ∀ {u a}, G.Edge u a → 2 ^ #(N.descendants a.1) + 2 ^ #(N.descendants a.1) ≤
      2 ^ #(N.descendants u.1) := by
    intro u a e
    have p := Network.down valid (rep.2.2.2.1 _ _ e)
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) p
  induction h with
  | empty => exact Nat.zero_le _
  | literal => exact Nat.one_le_pow _ _ (by decide)
  | descend e _ ih => have := lt e; omega
  | join f _ _ _ _ ih jh =>
    have z := rep.2.2.2.2 _ _ _ f
    have l := lt z.1
    have r := lt z.2
    rw [Tree.leafCount];omega
  | swapped f _ _ _ _ ih jh =>
    have z := rep.2.2.2.2 _ _ _ f
    have l := lt z.1
    have r := lt z.2
    rw [Tree.leafCount];omega

theorem best_exists (valid : N.Valid) (rep : G.Represents N) (H : Grammar n w) :
    Best G H (optimum G H) := by
  intro u z
  let P := fun k => ∃ T, Accepts G u T ∧ Accepts H z T ∧ k = T.leafCount
  have p : P 0 := ⟨.empty,.empty _,.empty _,rfl⟩
  obtain ⟨T,l,r,e⟩ := Nat.findGreatest_spec (Nat.zero_le (2^v)) p
  refine ⟨T,⟨l,r,?_⟩,e⟩
  intro U a b
  rw [← e]
  have h := a.limit valid rep
  have c : #(N.descendants u.1) ≤ v := by simpa using card_le_univ (N.descendants u.1)
  exact Nat.le_findGreatest (P := P) (h.trans (Nat.pow_le_pow_right (by decide) c))
    ⟨U,a,b,rfl⟩

theorem Best.le {s} (h : Best G H s) (a : Accepts G u T) (b : Accepts H z T) :
    T.leafCount ≤ s u z := by
  obtain ⟨_,m,e⟩ := h u z
  rw [e]
  exact m.2.2 T a b

theorem Best.flip {s} (h : Best G H s) : Best H G (fun z u => s u z) := by
  intro z u
  obtain ⟨T,⟨a,b,c⟩,e⟩ := h u z
  exact ⟨T,⟨b,a,fun _ f g => c _ g f⟩,e⟩

theorem Best.mono {s} (h : Best G H s) (a : Reaches G.Edge u b)
    (e : Reaches H.Edge z c) : s b c ≤ s u z := by
  obtain ⟨_,⟨l,r,_⟩,m⟩ := h b c
  rw [m]
  exact h.le (l.lift a) (r.lift e)

theorem Best.join {s} (h : Best G H s) (cg : Closed G) (ch : Closed H)
    (f : Fork G u a b) (k : Fork H z c d) : s a c + s b d ≤ s u z := by
  obtain ⟨_,⟨l,r,_⟩,m⟩ := h a c
  obtain ⟨_,⟨f',g',_⟩,j⟩ := h b d
  rw [m,j,← Tree.count_combine]
  exact h.le (Accepts.combine cg f l f') (Accepts.combine ch k r g')

end SparseMasn
