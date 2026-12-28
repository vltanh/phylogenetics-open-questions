module

public import ExplicitCover.Layers

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset

namespace Layers

lemma partition (X : Finset ℕ) :
    ∃ c : Finset ℕ → Family, ∀ A ⊆ X,
      A ∈ c A ∧ Chain X (c A) ∧ ∀ B ∈ c A, c B = c A := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => {∅},fun A a => ?_⟩
    obtain rfl := subset_empty.mp a
    refine ⟨rfl,⟨?_,?_,0,?_⟩,fun _ _ => rfl⟩
    · simp
    · simp
    simp
    omega
  | @insert x X hx ih =>
    obtain ⟨c,h⟩ := ih
    let tag (A : Finset ℕ) := x ∈ A ∧ ¬Peak (c (A.erase x)) (A.erase x)
    refine ⟨fun A => next (c (A.erase x)) x (tag A),fun A a => ?_⟩
    dsimp only
    obtain ⟨m,u,v⟩ := h _ (erase_sub a)
    refine ⟨⟨m,Iff.rfl⟩,?_,?_⟩
    · obtain ⟨l,r⟩ := u.sizes
      by_cases b : tag A
      · rw [eq_true b]
        exact side u r hx
      rw [eq_false b]
      exact main u r hx ⟨_,m⟩
    intro B b
    have e := v _ b.1
    have f : tag B = tag A := by
      apply propext
      unfold tag
      rw [e]
      exact b.2
    rw [e,f]

end Layers

/-- `lem:chains` A coloring by middle-rank representatives of symmetric chains. -/
theorem Proof.chain_labels (k : ℕ) :
    ∃ code : Finset ℕ → ℕ, (∀ A ⊆ range k, code A < middle k) ∧
      ∀ A ⊆ range k, ∀ B ⊆ range k, code A = code B → A ⊆ B ∨ B ⊆ A := by
  classical
  obtain ⟨c,h⟩ := Layers.partition (range k)
  let Y := powersetCard (k/2) (range k)
  have card : Fintype.card (↥Y) = middle k := by simp [Y,middle]
  let e := Fintype.equivFinOfCardEq card
  have assign : ∀ A ⊆ range k, ∃ i : ℕ, i < middle k ∧
      ∃ B : ↥Y, B.val ∈ c A ∧ (e B).val = i := by
    intro A a
    obtain ⟨m,u,_⟩ := h A a
    obtain ⟨l,r⟩ := u.sizes
    have d := (r A.card).mp ⟨A,m,rfl⟩
    rw [card_range] at d
    obtain ⟨B,b,f⟩ := (r (k/2)).mpr (by rw [card_range];omega)
    let z : ↥Y := ⟨B,mem_powersetCard.mpr ⟨u.sub _ b,f⟩⟩
    exact ⟨_,(e z).isLt,z,b,rfl⟩
  choose! code good info using assign
  refine ⟨code,good,?_⟩
  intro A a B b eq
  obtain ⟨P,p,g⟩ := info A a
  obtain ⟨Q,q,j⟩ := info B b
  obtain rfl : P = Q := e.injective (Fin.ext ((g.trans eq).trans j.symm))
  obtain ⟨aa,r,u⟩ := h _ a
  obtain ⟨bb,_,v⟩ := h _ b
  have eq' := (u _ p).symm.trans (v _ q)
  rw [← eq'] at bb
  exact r.comp _ aa _ bb

/-- `lem:middle` Distinct middle-rank subsets form an antichain of the required size. -/
theorem Proof.middle_sets (k : ℕ) :
    k ≤ middle k ∧ ∃ key : ℕ → Finset ℕ,
      (∀ i < middle k, key i ⊆ range k) ∧
      ∀ i < middle k, ∀ j < middle k, key i ⊆ key j → i = j := by
  classical
  let Y := powersetCard (k/2) (range k)
  have card : Fintype.card (↥Y) = middle k := by simp [Y,middle]
  let e := Fintype.equivFinOfCardEq card
  let f (i : ℕ) : Finset ℕ := if h : i < middle k then (e.symm ⟨i,h⟩).val else ∅
  have m (i : ℕ) (h : i < middle k) : f i ∈ Y := by
    dsimp [f]
    rw [dite_eq_left h]
    exact (e.symm _).property
  refine ⟨by simpa [middle] using Nat.choose_le_middle 1 k, f,fun i h =>
    (mem_powersetCard.mp (m i h)).1,?_⟩
  intro i a j b d
  have ei := (mem_powersetCard.mp (m i a)).2
  have ej := (mem_powersetCard.mp (m j b)).2
  have t := eq_of_subset_of_card_le d (ej.trans ei.symm).le
  dsimp [f] at t
  rw [dite_eq_left a,dite_eq_left b] at t
  exact congrArg Fin.val (e.symm.injective (Subtype.ext t))

end ExplicitCover
