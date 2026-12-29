module

public import TripletPareto.Forced

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

theorem old_cases : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide +kernel

theorem outside_front (z : Label r) (e : ¬ front r z) : z = .inl 1 ∨ z = .inl 3 := by
  cases z with
  | inr i => exact (e trivial).elim
  | inl x => rcases old_cases x with rfl|rfl|rfl|rfl|rfl <;> simp [front] at e ⊢

theorem zero_link (p : Pinned H) (i : Fin r) (z : Label r) (n : ¬ pocket r z) :
    Shows H (.inl 0) (.inr i) z := by
  cases z with
  | inr k => exact (n trivial).elim
  | inl x =>
    rcases old_cases x with rfl|rfl|rfl|rfl|rfl
    · exact (n rfl).elim
    · exact p.2.1 i (0,5,1) (by decide)
    · exact p.2.1 i (0,5,2) (by decide)
    · exact p.2.1 i (0,5,3) (by decide)
    exact p.2.1 i (0,5,4) (by decide)

theorem force_pocket (p : Pinned H) (i : Fin r) : H (pocket r) := by
  have pr : Proper (pocket r) :=
    ⟨⟨.inl 0,.inr i,rfl,trivial,by simp⟩,.inl 1,by simp [pocket]⟩
  apply force_cluster _ labels_complete p.1 pr (x := .inl 0) rfl
  intro y m d z n
  cases y with
  | inr j => exact zero_link p j z n
  | inl x => exact (d (congrArg Sum.inl (Eq.symm m))).elim

/-- `lem:front` A proper cluster containing zero, two, four and all copies occurs in every optimum. -/
theorem force_front (p : Pinned H) (i : Fin r) : H (front r) := by
  have pr : Proper (front r) :=
    ⟨⟨.inl 0,.inr i,.inl rfl,trivial,by simp⟩,.inl 1,by simp [front]⟩
  apply force_cluster _ labels_complete p.1 pr (x := .inl 0) (.inl rfl)
  intro y m d z n
  have g : ¬ pocket r z := by rcases outside_front _ n with rfl|rfl <;> simp [pocket]
  cases y with
  | inr j => exact zero_link p j z g
  | inl x =>
    refine combine_show p.1 (zero_link p i z g) (flip_show ?_)
    change x = 0 ∨ x = 2 ∨ x = 4 at m
    rcases m with rfl|rfl|rfl
    · exact (d rfl).elim
    · rcases outside_front _ n with rfl|rfl
      · exact p.2.1 i (2,5,1) (by decide)
      exact p.2.1 i (2,5,3) (by decide)
    rcases outside_front _ n with rfl|rfl
    · exact p.2.1 i (4,5,1) (by decide)
    exact p.2.1 i (4,5,3) (by decide)

theorem force_right (p : Pinned H) (i : Fin r) : H (rightPair r) := by
  have sep : Shows H (.inl 1) (.inl 3) (.inr i) := p.2.1 i (1,3,5) (by decide)
  obtain ⟨C,hc,c₁,c₃,n⟩ := sep
  have sub (z : Label r) (e : C z) : ¬ front r z := by
    intro f
    rcases p.1 hc (force_front p i) _ e f with h|h
    · exact (by simp [front] : ¬ front r (.inl 1)) (h _ c₁)
    exact n (h _ trivial)
  have eq : C = rightPair r := by
    funext z
    apply propext
    constructor
    · intro e
      rcases outside_front _ (sub z e) with rfl|rfl
      · exact .inl rfl
      exact .inr rfl
    cases z with
    | inr j => exact False.elim
    | inl x =>
      change x = 1 ∨ x = 3 → _
      rintro (rfl|rfl)
      · exact c₁
      exact c₃
  exact eq ▸ hc

theorem force_left (p : Pinned H) (i : Fin r) : H (leftPair r) := by
  have sep : Shows H (.inl 2) (.inl 4) (.inr i) := p.2.1 i (2,4,5) (by decide)
  obtain ⟨C,hc,c₂,c₄,n⟩ := sep
  have sub : Inside C (front r) :=
    (p.1 hc (force_front p i) _ c₂ (.inr (.inl rfl))).resolve_right fun h => n (h _ trivial)
  have dis (z : Label r) (e : C z) : ¬ pocket r z := by
    intro f
    rcases p.1 hc (force_pocket p i) _ e f with h|h
    · exact (by simp [pocket] : ¬ pocket r (.inl 2)) (h _ c₂)
    exact n (h _ trivial)
  have eq : C = leftPair r := by
    funext z
    apply propext
    constructor
    · intro e
      cases z with
      | inr j => exact (dis _ e trivial).elim
      | inl x =>
        have s : x = 0 ∨ x = 2 ∨ x = 4 := sub _ e
        exact s.resolve_left (dis _ e)
    cases z with
    | inr j => exact False.elim
    | inl x =>
      change x = 2 ∨ x = 4 → _
      rintro (rfl|rfl)
      · exact c₂
      exact c₄
  exact eq ▸ hc

theorem force_prefix (p : Pinned H) (j : Fin r) (pr : Proper (cloneBlock j)) :
    H (cloneBlock j) := by
  let a : Fin r := ⟨0,Nat.zero_lt_of_lt j.isLt⟩
  have ac : cloneBlock j (.inr a) := Nat.zero_le _
  apply force_cluster _ labels_complete p.1 pr ac
  intro y m d z n
  cases y with
  | inl x => exact False.elim m
  | inr b =>
    have ne : a ≠ b := fun e => d (congrArg Sum.inr e)
    have ab : a < b := Nat.lt_of_le_of_ne (Nat.zero_le _) (fun e => ne (Fin.ext e))
    cases z with
    | inl x => exact p.2.2 _ (pair_mem a b ab x)
    | inr k =>
      have bj : b ≤ j := m
      have jk : ¬ k ≤ j := n
      exact p.2.2 _ (prefix_mem a b k ab (by omega))

end
end TripletPareto
