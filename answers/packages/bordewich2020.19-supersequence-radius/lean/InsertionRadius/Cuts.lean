module
public import InsertionRadius.Slide
@[expose] public noncomputable section
namespace InsertionRadius
open Finset

theorem free_window (M : Finset ℕ) (w n : ℕ) (pos : 0 < w) (h : M.card < n) :
    ∃ j < n, ∀ b ∈ M, b < j*w ∨ (j+1)*w ≤ b := by
  have sm : (M.image fun i => i/w).card < (range n).card := by
    rw [card_range]; exact lt_of_le_of_lt card_image_le h
  obtain ⟨j,hj,miss⟩ := not_subset.mp (show ¬range n ⊆ M.image (fun i => i/w) from
    fun sub => sm.not_ge (card_le_card sub))
  refine ⟨j,mem_range.mp hj,fun b hb => ?_⟩
  by_contra! no
  exact miss (mem_image.mpr ⟨b,hb,le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr no.2))
    ((Nat.le_div_iff_mul_le pos).mpr no.1)⟩)

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b := by
  rcases lt_trichotomy a b with g|e|g
  · exfalso
    apply aper (b-a) (by omega) (by omega)
    intro j hj
    rw [show a+(j+(b-a)) = b+j by omega]
    exact matchRun j (by omega)
  · exact e
  exfalso
  apply aper (a-b) (by omega) (by omega)
  intro j hj
  rw [matchRun _ hj,show b+(j+(a-b)) = a+j by omega]

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 := by
  obtain ⟨pos,per,least⟩ := cyc
  obtain ⟨j,lt,eq⟩ : ∃ j < p, (a+j)%p = 0 := by
    have al := Nat.mod_lt a pos
    by_cases e : a%p = 0
    · exact ⟨0,pos,e⟩
    exact ⟨p-a%p,by omega,by rw [Nat.add_mod,Nat.mod_eq_of_lt (show p-a%p < p by omega),
      Nat.add_sub_of_le al.le,Nat.mod_self]⟩
  refine ⟨j,lt,eq,?_⟩
  have rot (x i : ℕ) : f (x+i) = f (x%p+i) := by
    calc
      f (x+i) = f ((x+i)%p) := per _
      _ = f (x%p+i) := by rw [←Nat.mod_add_mod]; exact (per _).symm
  by_contra ne
  obtain ⟨i,hi,bad⟩ := least ((b+j)%p) (by omega) (Nat.mod_lt _ pos)
  have z := matchRun (j+i) (by omega)
  rw [←add_assoc,←add_assoc,rot (a+j),rot (b+j),eq,zero_add] at z
  exact bad z

end InsertionRadius
