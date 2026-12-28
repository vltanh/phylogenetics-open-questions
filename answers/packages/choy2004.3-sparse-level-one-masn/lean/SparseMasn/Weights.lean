module

public import SparseMasn.Crossings

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}


theorem exit_step (k : u.1 ∉ B) : Exit G B u x ↔ ∃ a, G.Edge u a ∧ Exit G B a x := by
  constructor
  · rintro ⟨r,m⟩
    obtain d|⟨a,e,p⟩ := r.first
    · exact (k (d.symm ▸ m)).elim
    · exact ⟨a,e.2,p,m⟩
  · rintro ⟨_,e,w⟩
    exact w.edge k e

theorem boundary_rec (u : State v) :
    boundary G B u = if u.1 ∈ B then {u}
      else (G.descend u).toFinset.biUnion (boundary G B) := by
  split
  · rename_i h
    ext x
    simp only [boundary,mem_singleton,mem_filter,mem_univ,true_and]
    constructor
    · intro e
      exact e.1.first.elim Eq.symm (fun ⟨_,g,_⟩ => (g.1 h).elim)
    · rintro rfl; exact ⟨.refl _,h⟩
  · rename_i h
    ext x
    simp [boundary,exit_step h,Grammar.Edge]

theorem side_step (k : u.1 ∉ B) :
    Side G B u x a ↔ (∃ b, Fork G u a b ∧ Exit G B b x) ∨
      ∃ b, G.Edge u b ∧ Side G B b x a := by
  constructor
  · rintro ⟨b,⟨y,l,f⟩,e⟩
    rcases l.1.first with rfl|⟨t,j,p⟩
    · exact .inl ⟨b,f,e⟩
    · exact .inr ⟨t,j.2,b,⟨y,⟨p,l.2⟩,f⟩,e⟩
  · rintro (⟨b,f,e⟩|⟨t,j,b,⟨y,l,f⟩,e⟩)
    · exact ⟨b,⟨u,.refl k,f⟩,e⟩
    · exact ⟨b,⟨y,(Local.edge j k l.start).trans l,f⟩,e⟩

theorem weight_ge (h : Side G B u x a) (f : State v → ℕ) :
    f a ≤ weight G B u x f := le_sup (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem weight_pos {f : State v → ℕ} (h : 0 < weight G B u x f) :
    ∃ a, Side G B u x a ∧ weight G B u x f = f a := by
  by_cases k : (univ.filter (Side G B u x)).Nonempty
  · obtain ⟨a,m,e⟩ := exists_mem_eq_sup _ k f
    exact ⟨a,(mem_filter.mp m).2,e⟩
  · rw [weight,not_nonempty_iff_eq_empty.mp k,sup_empty] at h
    exact (lt_irrefl _ h).elim

theorem weight_zero (co : Closed G) (k : x ∉ boundary G B u) (f : State v → ℕ) :
    weight G B u x f = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro p
  obtain ⟨_,h,_⟩ := weight_pos p
  exact k (mem_filter.mpr ⟨mem_univ _,h.exit co⟩)

theorem weight_rec (u x : State v) (f : State v → ℕ) :
    weight G B u x f = if u.1 ∈ B then 0 else
      max ((adjacentSides G B u x).sup f)
        ((G.descend u).toFinset.sup (fun a => weight G B a x f)) := by
  split
  · rename_i h
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨_,⟨_,⟨_,l,_⟩,_⟩,_⟩ := weight_pos p
    exact l.start h
  · rename_i h
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      rcases (side_step h).mp (mem_filter.mp ha).2 with l|⟨b,e,t⟩
      · exact le_max_of_le_left (le_sup (mem_filter.mpr ⟨mem_univ _,l⟩))
      · exact le_max_of_le_right (le_trans (weight_ge t f)
          (le_sup (f := fun b => weight G B b x f) (List.mem_toFinset.mpr e)))
    · apply max_le
      · exact Finset.sup_le (fun a ha => weight_ge ((side_step h).mpr (.inl (mem_filter.mp ha).2)) f)
      · apply Finset.sup_le
        intro b hb
        apply Finset.sup_le
        intro a ha
        exact weight_ge ((side_step h).mpr
          (.inr ⟨b,List.mem_toFinset.mp hb,(mem_filter.mp ha).2⟩)) f

theorem shortcut_lower (sa : Side G B u x a) (sd : Side H C z r d)
    (cg : Closed G) (ch : Closed H) :
    s a r + s x d ≤ shortcut G B H C s u z := by
  apply le_max_of_le_right
  apply le_max_of_le_right
  have m : (x,r) ∈ boundary G B u ×ˢ boundary H C z :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,sa.exit cg⟩,
      mem_filter.mpr ⟨mem_univ _,sd.exit ch⟩⟩
  exact le_trans (Nat.add_le_add (weight_ge sa (fun a => s a r))
    (weight_ge sd (fun d => s x d))) (le_sup (b := (x,r)) (f := fun p =>
      weight G B u p.1 (fun a => s a p.2) + weight H C z p.2 (fun c => s p.1 c)) m)

end SparseMasn
