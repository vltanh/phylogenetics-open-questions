module
public import UniversalFive.Quartets
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

def Tri (u v w : ℕ) : Prop :=
  (u < v ∧ v = w) ∨ (v < w ∧ w = u) ∨ (w < u ∧ u = v)

structure Dendro (n : ℕ) where
  d : Fin n → Fin n → ℕ
  sym : ∀ a b, d a b = d b a
  tri : ∀ ⦃a b c⦄, a ≠ b → a ≠ c → b ≠ c → Tri (d a b) (d a c) (d b c)

namespace Dendro
variable {n : ℕ} (D : Dendro n) {a b c e x : Fin n}

def near (a b c e : Fin n) := D.d a b < D.d a c ∧ D.d a b < D.d a e

def tree : Profile n :=
  fun a b c e => distinct a b c e ∧ (D.near a b c e ∨ D.near c e a b)

theorem turn (q : distinct a b c e) (v : D.near a b c e) : D.near b a c e := by
  obtain ⟨ab,ac,ae,bc,be,_⟩ := q
  have r := D.tri ab ac bc
  have s := D.tri ab ae be
  unfold Tri at *
  unfold near at v ⊢
  rw [D.sym b a]
  omega

theorem choose (q : distinct a b c e) :
    D.tree a b c e ∨ D.tree a c b e ∨ D.tree a e b c := by
  obtain ⟨ab,ac,ae,bc,be,ce⟩ := q
  have r := D.tri ab ac bc
  have s := D.tri ab ae be
  have t := D.tri ac ae ce
  have u := D.tri bc be ce
  have q1 : distinct a b c e := ⟨ab,ac,ae,bc,be,ce⟩
  have q2 : distinct a c b e := ⟨ac,ab,ae,bc.symm,ce,be⟩
  have q3 : distinct a e b c := ⟨ae,ab,ac,be.symm,ce.symm,bc⟩
  by_cases i : D.near a b c e
  · exact Or.inl ⟨q1,Or.inl i⟩
  by_cases j : D.near a c b e
  · exact Or.inr (Or.inl ⟨q2,Or.inl j⟩)
  by_cases k : D.near a e b c
  · exact Or.inr (Or.inr ⟨q3,Or.inl k⟩)
  have v : D.near c e a b ∨ D.near b e a c ∨ D.near b c a e := by
    unfold Tri at *
    unfold near at *
    rw [D.sym c a,D.sym c b,D.sym b a]
    omega
  rcases v with v|v|v
  · exact Or.inl ⟨q1,Or.inr v⟩
  · exact Or.inr (Or.inl ⟨q2,Or.inr v⟩)
  · exact Or.inr (Or.inr ⟨q3,Or.inr v⟩)

theorem excludes (q : D.tree a b c e) : ¬ D.tree a c b e := by
  obtain ⟨⟨ab,ac,ae,bc,be,ce⟩,q⟩ := q
  rintro ⟨_,f⟩
  have r := D.tri ab ac bc
  have s := D.tri ab ae be
  have t := D.tri ac ae ce
  have u := D.tri bc be ce
  unfold Tri at *
  unfold near at q f
  rw [D.sym c a,D.sym c b] at q
  rw [D.sym b a] at f
  omega

theorem binary_tree : binary D.tree := by
  refine ⟨fun _ _ _ _ h => h.1,?_,?_,fun _ _ _ _ => D.choose,?_,?_⟩
  · intro a b c d
    constructor
    all_goals
      rintro ⟨h,u|u⟩
      · exact ⟨by unfold distinct at *; tauto,Or.inl (D.turn h u)⟩
      · exact ⟨by unfold distinct at *; tauto,Or.inr u.symm⟩
  · intro a b c d
    unfold tree distinct
    tauto
  · intro a b c e h
    refine ⟨D.excludes h,?_⟩
    have g : D.tree a b e c := by
      obtain ⟨q,v|v⟩ := h
      · exact ⟨by unfold distinct at *; tauto,Or.inl v.symm⟩
      · exact ⟨by unfold distinct at *; tauto,Or.inr (D.turn (by unfold distinct at *; tauto) v)⟩
    exact D.excludes g
  · intro a b c d x q xa xb xc xd
    obtain ⟨w,v⟩ := q
    have f : distinct a x c d := by unfold distinct at *; tauto
    have g : distinct a b c x := by unfold distinct at *; tauto
    rcases v with v|v
    · by_cases h : D.d a b < D.d a x
      · exact Or.inr ⟨g,Or.inl ⟨v.1,h⟩⟩
      exact Or.inl ⟨f,Or.inl ⟨lt_of_le_of_lt (le_of_not_gt h) v.1,
        lt_of_le_of_lt (le_of_not_gt h) v.2⟩⟩
    · by_cases h : D.d c d < D.d c x
      · exact Or.inl ⟨f,Or.inr ⟨v.1,h⟩⟩
      exact Or.inr ⟨g,Or.inr ⟨lt_of_le_of_lt (le_of_not_gt h) v.1,
        lt_of_le_of_lt (le_of_not_gt h) v.2⟩⟩

def comb (n : ℕ) : Dendro n where
  d a b := max a.val b.val
  sym _ _ := max_comm _ _
  tri := by intro a b c ab ac bc; unfold Tri; omega

end Dendro
end UniversalFive
